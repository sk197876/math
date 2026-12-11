(** Federer (1969), 4.1.29, p. 386: on a compact retract,
    the local Lipschitz alternative gives a Lipschitz neighbourhood
    retraction after shrinking its original domain. Choose a compact
    neighbourhood by 4.1.14, p. 370, then use the preceding
    compact local Lipschitz bound from 2.2.7, p. 64.
    No point is chosen from the retract. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  SmoothCompactSet SmoothCompactNeighbourhoods OpenLocalLipschitzCompact
  LipschitzNeighbourhoodRetractUP LipschitzNeighbourhoodRetractBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_local_lipschitz_retract_is_lipschitz_retract]:
    the local neighbourhood-retraction alternative of 4.1.29,
    p. 386, suffices in its compact-index arguments. The same
    map is retained on a smaller neighbourhood, with its original
    range and fixed points. A finite Lipschitz bound is derived
    from compactness rather than added as an input hypothesis.
    Empty retracts and the Euclidean zero-dimensional case remain. *)
Theorem compact_local_lipschitz_retract_is_lipschitz_retract
    (R : realType) n (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U) :
  @is_metric_local_lipschitz_neighbourhood_retract R
    (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
    U (smooth_compact_carrier K) ->
  @is_metric_lipschitz_neighbourhood_retract R
    (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))
    U (smooth_compact_carrier K).
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
move=> [W [r [hGeometry hLocal]]].
have hKW : smooth_compact_carrier K `<=` W.
  exact: (@metric_neighbourhood_retraction_contains R XT U
    (smooth_compact_carrier K) W r hGeometry).
have hOpenU : @open XT U.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX U x).1 (@hU x hx).
have hOpenW : @open XT W.
  have [O [hO ->]] := @metric_neighbourhood_retraction_relative_open
    R XT U (smooth_compact_carrier K) W r hGeometry.
  exact: openI hOpenU hO.
have hW : forall x, W x -> norm_domain_interior NX W x.
  move=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).2
    (open_nbhs_nbhs (conj hOpenW hx)).
pose KW := @Build_smooth_compact_set R X NX hNX W
  (smooth_compact_carrier K) hKW (smooth_compact_is_compact K).
have [J hJ] := @smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) W hW KW.
pose W0 : set XT := @interior XT (smooth_compact_carrier J).
have hJW : smooth_compact_carrier J `<=` W := smooth_compact_in_domain J.
have hW0J : W0 `<=` smooth_compact_carrier J :=
  @interior_subset XT (smooth_compact_carrier J).
have hWU : W `<=` U.
  exact: (@metric_neighbourhood_retraction_in_ambient R XT U
    (smooth_compact_carrier K) W r hGeometry).
have hW0U : W0 `<=` U by move=> x hx; exact: hWU x (hJW x (hW0J x hx)).
have hGeometry0 : @is_metric_neighbourhood_retraction_geometry R XT U
    (smooth_compact_carrier K) W0 r.
  constructor.
  - exists W0; split; first exact: (@open_interior XT (smooth_compact_carrier J)).
    apply: funext=> x; apply: propext; split.
    + move=> hx; split; first exact: hW0U x hx.
      exact: hx.
    + by move=> [_ hx].
  - move=> x hx.
    exact: (@norm_domain_interior_neighbourhood R X NX hNX
      (smooth_compact_carrier J) x).1 (hJ x hx).
  - move=> x hx.
    exact: (@metric_neighbourhood_retraction_range R XT U
      (smooth_compact_carrier K) W r hGeometry x (hJW x (hW0J x hx))).
  - exact: (@metric_neighbourhood_retraction_fixed R XT U
      (smooth_compact_carrier K) W r hGeometry).
have hLipJ := @norm_open_local_lipschitz_compact R X X NX NX hNX hNX
  W r (smooth_compact_carrier J) hW hLocal (smooth_compact_is_compact J) hJW.
exists W0, r; split; first exact: hGeometry0.
exact: (@metric_lipschitz_on_subset R XT XT (smooth_compact_carrier J) W0 r hW0J hLipJ).
Qed.
