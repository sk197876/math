(** Federer (1969), 4.1.29, p. 386, compact-subset example:
    the actual norm-metric Euclidean line is the scalar real line.
    Reuse the existing scalar-coordinate inverse maps and the identity
    between the inner-product and own-norm topologies. This transports
    the empty-interior condition without changing its original meaning. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology num_normedtype
  pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormMetric
  EuclideanOneCoordinate InnerOwnNormTopology HomeomorphismUP
  RealEmptyInteriorDisconnected.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.

(** Source for [euclidean_norm_line_homeomorphism]: the scalar
    identification R^1 = R used by the compact-subset example
    in 4.1.29, p. 386. Both maps are the existing
    coordinate maps, with no new metric or selected point. *)
Theorem euclidean_norm_line_homeomorphism (R : realType) :
  is_homeomorphism_with_inverse
    (fun t : R^o =>
      (@euclidean_one_embed R t : real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R 1%N))))
    (fun x : real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R 1%N)) =>
      (@euclidean_one_project R x : R^o)).
Proof.
pose hOwn := @inner_own_norm_homeomorphism R (R_n R 1%N)
  (@euclidean_inner_product R 1%N) (@euclidean_inner_productP R 1%N).
constructor.
- move=> t.
  exact: (continuous_comp (@euclidean_one_embed_continuous R t)
    (@homeomorphism_continuous _ _ _ _ hOwn (@euclidean_one_embed R t))).
- move=> x.
  exact: (continuous_comp
    (@homeomorphism_inverse_continuous _ _ _ _ hOwn x)
    (@euclidean_one_project_continuous R x)).
- exact: (@euclidean_one_embedK R).
- exact: (@euclidean_one_projectK R).
Qed.

(** Source for [euclidean_line_empty_interior_totally_disconnected]:
    the empty-interior hypothesis in the last example of
    4.1.29, p. 386, forces every connected subset of
    its actual Euclidean compact set to be a singleton.
    Compactness and positive measure are not needed for this step. *)
Theorem euclidean_line_empty_interior_totally_disconnected (R : realType)
    (K : set (R_n R 1%N)) :
  @interior (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R 1%N))) K = set0 ->
  @totally_disconnected (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R 1%N))) K.
Proof.
exact: (@homeomorphic_real_empty_interior_totally_disconnected R
  (real_norm_metric_space
    (inner_norm_real_norm (@euclidean_inner_productP R 1%N)))
  (fun t : R^o => @euclidean_one_embed R t)
  (fun x => (@euclidean_one_project R x : R^o))
  (@euclidean_norm_line_homeomorphism R) K).
Qed.
