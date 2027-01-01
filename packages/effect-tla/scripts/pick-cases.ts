// Picks the sampled cases by a fixed rule, so that nobody chooses them: from each group, the models with the lowest hash of
// their path, one from each group in turn, until there are 40. It removes
// the recorded answers of the old picks, so record again after it. Run from the package: bun scripts/pick-cases.ts
import { createHash } from 'node:crypto'
import { mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs'
import { join, relative } from 'node:path'

const FROM = '../conformance/test/tlc'
const TO = 'cases/sampled'
const COUNT = 40

interface Case {
  readonly group: string
  readonly path: string
  readonly name: string
  readonly module: string
  readonly config: string
}

const hash = (path: string): string => createHash('sha256').update(path).digest('hex')

/** A model in one file with its own configuration and nothing that changes how it is run. */
const caseIn = (path: string): Case | undefined => {
  const source = readFileSync(join(FROM, path), 'utf8')
  const header = /^\(\*---\n([\s\S]*?)---\*\)\n/.exec(source)
  if (header === null) return undefined
  const settings = header[1] ?? ''
  const config = /^config: \|-?\n((?: {2}.*\n|\n)+)/m.exec(settings)?.[1]
  if (config === undefined || /^(args|includes|files|stack|contexts):/m.test(settings)) return undefined
  const module = source.slice(header[0].length).replace(/\n\(\*--- recorded\n[\s\S]*$/, '\n')
  const name = /^-{4,}\s*MODULE\s+(\w+)/m.exec(module)?.[1]
  return name === undefined ? undefined : { group: path.split('/')[0] ?? '', path, name, module, config: config.replaceAll(/^ {2}/gm, '') }
}

const paths = readdirSync(FROM, { recursive: true, withFileTypes: true })
  .filter((entry) => entry.isFile() && entry.name.endsWith('.tla'))
  .map((entry) => relative(FROM, join(entry.parentPath, entry.name)))
  .sort((a, b) => hash(a) < hash(b) ? -1 : 1)

const byGroup = new Map<string, Array<Case>>()
for (const path of paths) {
  const group = path.split('/')[0] ?? ''
  const held = byGroup.get(group) ?? []
  if (held.length >= COUNT) continue
  const found = caseIn(path)
  if (found !== undefined) byGroup.set(group, [...held, found])
}

const groups = [...byGroup.keys()].sort()
const picked: Array<Case> = []
for (let turn = 0; picked.length < COUNT; turn += 1) {
  for (const group of groups) {
    const next = byGroup.get(group)?.[turn]
    if (next !== undefined && picked.length < COUNT) picked.push(next)
  }
}

rmSync(TO, { recursive: true, force: true })
for (const { group, name, module, config, path } of picked) {
  const folder = join(TO, `${group}-${name}`)
  mkdirSync(folder, { recursive: true })
  writeFileSync(join(folder, `${name}.tla`), module)
  writeFileSync(join(folder, `${name}.cfg`), config)
  console.log(path)
}
