// Shared snapshot access for the spatial views. Failed requests can be retried.
window.SpatialProof = (() => {
  let pending;
  async function fetchSnapshot() {
    const response = await fetch('interior.gz');
    if (!response.ok) throw Error('HTTP ' + response.status);
    const bytes = new Uint8Array(await response.arrayBuffer());
    return bytes[0] === 31
      ? await new Response(new Blob([bytes]).stream().pipeThrough(new DecompressionStream('gzip'))).json()
      : JSON.parse(new TextDecoder().decode(bytes));
  }
  function load(scene) {
    if (typeof scene === 'function') return scene();
    if (typeof scene?.interiorData === 'function') return scene.interiorData();
    if (!pending) pending = fetchSnapshot().catch(error => { pending = null; throw error; });
    return pending;
  }
  function valid(proof, theory, prop) {
    const root = prop?.lean;
    return !!(root && proof?.propositionRoots?.[prop.id] === root &&
      proof.roots?.[theory?.id]?.includes(root) && proof.nodes?.[root]);
  }
  return {load, valid};
})();
