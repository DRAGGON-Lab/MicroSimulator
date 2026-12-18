def A (drag : g.shape.Face → K) : Matrix g.shape.Face g.shape.Face K :=
  WeightedGraph.laplacian g.w + diagonal g.hold + diagonal (g.dragOn drag)
