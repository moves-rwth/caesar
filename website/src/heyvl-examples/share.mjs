// The catalog ID also selects the verification arguments for an edited program.
export function playgroundPath(id) {
  return '/playground?example=' + encodeURIComponent(id);
}

// Keep the full edited source independent of future changes to that example.
export async function playgroundLink(id, code) {
  const path = playgroundPath(id);
  if (code === undefined) return path;
  const compressed = new Blob([code]).stream().pipeThrough(new CompressionStream('deflate'));
  const bytes = new Uint8Array(await new Response(compressed).arrayBuffer());
  let binary = '';
  for (const byte of bytes) binary += String.fromCharCode(byte);
  return path + '#z=' + btoa(binary).replaceAll('+', '-').replaceAll('/', '_').replace(/=+$/, '');
}

export async function sharedSource(hash) {
  const payload = new URLSearchParams(hash.slice(1)).get('z');
  if (payload === null) return;
  const binary = atob(payload.replaceAll('-', '+').replaceAll('_', '/'));
  const bytes = Uint8Array.from(binary, c => c.charCodeAt(0));
  const decoded = new Blob([bytes]).stream().pipeThrough(new DecompressionStream('deflate'));
  return new Response(decoded).text();
}
