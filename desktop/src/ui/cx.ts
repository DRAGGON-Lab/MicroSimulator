// Joins class names, leaving out what is not one.
export function cx(
  ...names: ReadonlyArray<string | false | null | undefined>
): string {
  return names.filter(Boolean).join(" ");
}
