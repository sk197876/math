(** Federer (1969), 4.1.29, p. 386: a compact Lipschitz
    neighbourhood retract has an original compact neighbourhood
    inside the domain of its retraction. The neighbourhood and
    map are taken from the independent definition; the compact
    enlargement is the preceding 4.1.14 result, p. 370.
    Empty compact sets and dimension zero are retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  SmoothCompactSet SmoothCompactNeighbourhoods
  LipschitzNeighbourhoodRetractUP LipschitzNeighbourhoodRetractBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [lipschitz_retract_compact_neighbourhood_exists]:
    the original compact-neighbourhood choice in the retraction
    argument of 4.1.29, p. 386. Its domain remains an open
    neighbourhood in the original U. The same map retains its
    original finite Lipschitz bound, range in K and identity on K;
    no global bound on U or nonempty-set hypothesis is added. *)
Theorem lipschitz_retract_compact_neighbourhood_exists
    (R : realType) n (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (hRetract : @is_metric_lipschitz_neighbourhood_retract R
      (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))
      U (smooth_compact_carrier K)) :
  exists W : set (R_n R n), exists r : R_n R n -> R_n R n,
  exists hW : forall x, W x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) W x,
  exists J : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) W,
    @is_metric_lipschitz_neighbourhood_retraction R
      (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n)))
      U (smooth_compact_carrier K) W r /\
    forall x, smooth_compact_carrier K x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n))
      (smooth_compact_carrier J) x.
Proof.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
have [W [r [hGeometry hLip]]] := hRetract.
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
exists W, r, hW, J; split; first exact: (conj hGeometry hLip).
exact: hJ.
Qed.
