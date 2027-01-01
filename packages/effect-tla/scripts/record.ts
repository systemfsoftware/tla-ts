// Records the official checker's answer for every case, next to the case. It needs TLC 1.7.4 as TLC_JAR, Java 21 as JAVA, and
// bubblewrap, and it runs TLC with no network. Run from the package: bun scripts/record.ts
import { execFile } from 'node:child_process'
import { createHash } from 'node:crypto'
import { copyFileSync, mkdirSync, mkdtempSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { availableParallelism, tmpdir } from 'node:os'
import { join } from 'node:path'
import { promisify } from 'node:util'
import { stateLine } from '../src/__tests__/tlc-text.js'

const JAR_SHA256 = '936a262061c914694dfd669a543be24573c45d5aa0ff20a8b96b23d01e050e88'
const jar = process.env['TLC_JAR'] ?? ''
const java = process.env['JAVA'] ?? 'java'
const run = promisify(execFile)

if (createHash('sha256').update(readFileSync(jar)).digest('hex') !== JAR_SHA256) throw new Error('TLC_JAR is not the official TLC 1.7.4')
const version = await run(java, ['-version'])
if (!version.stderr.includes('version "21.')) throw new Error(`JAVA is not Java 21: ${version.stderr}`)

/** The state printed as `x = 1`, or as a list of such lines. */
const stateIn = (block: string): string =>
  stateLine(Object.fromEntries(
    `\n${block.trim()}`.split(/\n(?=\/\\ )/).flatMap((part) => {
      const found = /^\s*(?:\/\\ )?(\w+) = ([\s\S]*)$/.exec(part)
      return found === null ? [] : [[found[1] ?? '', found[2] ?? '']]
    }),
  ))

/** TLC's exit codes for an answer about the model: a wrong assumption, a broken property, an error in the model or its files. */
const ANSWERS: ReadonlySet<number> = new Set([0, 10, 11, 12, 13, 75, 76, 77, 150, 151, 255])

/** Refuses a run that says nothing about the model, so that it is never saved as an answer. */
const verdictOf = (exit: number | string, output: string): string => {
  if (!ANSWERS.has(Number(exit)) || !output.startsWith('TLC2 Version 2.') || !/^Finished in /m.test(output) || output.includes('OutOfMemoryError')) {
    throw new Error(`TLC gave no answer, exit ${exit}: ${output.slice(0, 2000)}`)
  }
  if (exit === 0) return 'Passed'
  if (exit === 11) return 'Deadlocked'
  return exit === 12 || exit === 13 || /is equal to FALSE|^Error: Assumption .* is false/m.test(output) ? 'Violated' : 'Refused'
}

const record = async (folder: string): Promise<void> => {
  const name = readdirSync(folder).find((file) => file.endsWith('.tla'))?.slice(0, -4) ?? ''
  const work = mkdtempSync(join(tmpdir(), 'tlc-'))
  for (const file of [`${name}.tla`, `${name}.cfg`]) copyFileSync(join(folder, file), join(work, file))
  const sealed = ['--unshare-all', '--die-with-parent', '--ro-bind', '/', '/', '--dev', '/dev', '--proc', '/proc', '--tmpfs', '/tmp', '--bind', work, '/mnt', '--chdir', '/mnt']
  const tlc = [java, '-XX:+UseSerialGC', '-Xmx1g', '-cp', jar, 'tlc2.TLC', '-workers', '1', '-metadir', '/tmp/states', '-dump', 'states', '-config', `${name}.cfg`, `${name}.tla`]
  const { exit, output } = await run('bwrap', [...sealed, ...tlc], { maxBuffer: 2 ** 28 }).then(
    ({ stdout }) => ({ exit: 0, output: stdout }),
    (error: { readonly code: number | string; readonly stdout: string }) => ({ exit: error.code, output: error.stdout }),
  )
  const verdict = verdictOf(exit, output)
  const trace = output.split(/^State \d+:.*$|is violated by the initial state:$/m).slice(1).map((block) => stateIn(block.split(/\n\s*\n/)[0] ?? ''))
  // TLC leaves a first state that breaks an invariant out of its dump, and still prints it in the trace.
  const dumped = verdict === 'Refused' ? [] : readFileSync(join(work, 'states.dump'), 'utf8').split(/^State \d+:$/m).slice(1).map(stateIn)
  const states = verdict === 'Refused' ? [] : [...new Set([...dumped, ...trace])].toSorted((a, b) => a < b ? -1 : 1)
  const error = verdict === 'Refused' ? { error: /^Error: (.*)$/m.exec(output)?.[1] ?? 'TLC printed no reason' } : {}
  const answer = { verdict, ...error, trace: verdict === 'Refused' ? [] : trace, states }
  writeFileSync(join(folder, 'tlc.json'), `${JSON.stringify(answer, undefined, 1)}\n`)
  rmSync(work, { recursive: true, force: true })
  console.log(`${verdict}\t${states.length}\t${folder}\t${'error' in error ? error.error : ''}`)
}

const folders = ['traps', 'sampled'].flatMap((list) => readdirSync(join('cases', list)).map((folder) => join('cases', list, folder)))
mkdirSync(tmpdir(), { recursive: true })
await Promise.all(Array.from({ length: Math.min(8, availableParallelism()) }, async () => {
  for (let folder = folders.pop(); folder !== undefined; folder = folders.pop()) await record(folder)
}))
