// Reads the text both checkers print, without any code of the checker under test. A value gets one text, whatever order its
// sets and functions were printed in.

interface Reader {
  readonly skip: (text: string) => boolean
  readonly need: (text: string) => void
  readonly match: (pattern: RegExp) => string | undefined
  readonly done: () => boolean
}

const readerOf = (source: string): Reader => {
  let at = 0
  const blank = (): void => {
    while (/\s/.test(source.charAt(at))) at += 1
  }
  const skip = (text: string): boolean => {
    blank()
    if (!source.startsWith(text, at)) return false
    at += text.length
    return true
  }
  return {
    skip,
    need: (text) => {
      if (!skip(text)) throw new Error(`expected ${text} at ${at} in ${source}`)
    },
    match: (pattern) => {
      blank()
      const found = pattern.exec(source.slice(at))?.[0]
      at += found?.length ?? 0
      return found
    },
    done: () => {
      blank()
      return at === source.length
    },
  }
}

const functionText = (pairs: ReadonlyArray<readonly [string, string]>): string => {
  const held = new Map(pairs)
  const places = pairs.map((_, index) => held.get(String(index + 1)))
  return places.every((value) => value !== undefined)
    ? `<<${places.join(', ')}>>`
    : `(${[...held].map(([at, value]) => `${at} :> ${value}`).sort().join(' @@ ')})`
}

const readValue = (reader: Reader): string => {
  const listed = (close: string): ReadonlyArray<string> => {
    const items: Array<string> = []
    if (reader.skip(close)) return items
    do items.push(readValue(reader))
    while (reader.skip(','))
    reader.need(close)
    return items
  }
  const paired = (key: () => string, arrow: string, between: string, close: string): string => {
    const pairs: Array<readonly [string, string]> = []
    do {
      const at = key()
      reader.need(arrow)
      pairs.push([at, readValue(reader)])
    } while (reader.skip(between))
    reader.need(close)
    return functionText(pairs)
  }
  if (reader.skip('<<')) return functionText(listed('>>').map((value, index) => [String(index + 1), value]))
  if (reader.skip('{')) return `{${[...new Set(listed('}'))].sort().join(', ')}}`
  if (reader.skip('[')) return paired(() => `"${reader.match(/^\w+/) ?? ''}"`, '|->', ',', ']')
  if (reader.skip('(')) return paired(() => readValue(reader), ':>', '@@', ')')
  const simple = reader.match(/^(?:"(?:[^"\\]|\\.)*"|-?\w+)/)
  if (simple === undefined) throw new Error('expected a value')
  if (!/^-?\d+$/.test(simple) || !reader.skip('..')) return simple
  const low = Number(simple)
  const high = Number(reader.match(/^-?\d+/))
  return `{${Array.from({ length: Math.max(0, high - low + 1) }, (_, index) => String(low + index)).sort().join(', ')}}`
}

/** One text for a value, the same for every way to print it. */
export const canonical = (source: string): string => {
  const reader = readerOf(source)
  const value = readValue(reader)
  if (!reader.done()) throw new Error(`more than one value in ${source}`)
  return value
}

/** One line for a state. */
export const stateLine = (values: Readonly<Record<string, string>>): string =>
  Object.entries(values).map(([name, value]) => `${name} = ${canonical(value)}`).sort().join(' /\\ ')
