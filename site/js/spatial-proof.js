// Shared snapshot access for the spatial views. Failed requests can be retried.
window.SpatialProof = (() => {
  const snapshot = readingData('interior.gz');
  function load(scene) {
    if (typeof scene === 'function') return scene();
    if (typeof scene?.interiorData === 'function') return scene.interiorData();
    return snapshot();
  }
  function valid(proof, theory, prop) {
    const root = prop?.lean;
    return !!(root && proof?.propositionRoots?.[prop.id] === root &&
      proof.roots?.[theory?.id]?.includes(root) && proof.nodes?.[root]);
  }
  return {load, valid};
})();
