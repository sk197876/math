(** Federer (1969), 4.1.29, p. 387: between any closed C
    and open W containing it there is a closed local Lipschitz
    neighbourhood retract D with C contained in Int D and D in W.
    The proof is the printed smooth-separator, regular-level and
    identity/level retraction argument. Dimension zero is handled
    directly, without requiring a positive-dimensional regular level. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm HilbertFormCompactness RealNormUP NormMetric
  RealMetricBackground ScalarNormExtendedEmbedding NormDifferentialUP
  NormClassOneUP NormClassZeroTopology NormRegularity RetractionUP
  LipschitzNeighbourhoodRetractUP SmoothClosedOpenSeparation
  ScalarRegularLevelRetraction SuperlevelSeparationGeometry
  MetricThresholdRetraction ClassOneThresholdRetraction
  OpenSetNeighbourhoodRetract.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [positive_euclidean_retract_separation]: the
    printed proof of the separation assertion in 4.1.29, p. 387,
    for positive ambient dimension. The original closed set may
    be unbounded or empty; no compactness is imposed on W or D. *)
Theorem positive_euclidean_retract_separation (R : realType) n
    (C W : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) :
  (0 < n)%N -> closed C -> open W -> C `<=` W ->
  exists D,
    closed D /\ C `<=` interior D /\ D `<=` W /\
    is_metric_local_lipschitz_neighbourhood_retract R
      (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) setT D.
Proof.
move=> hN hC hW hCW.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose hNR := @scalar_absolute_value_norm R.
have [psi [hClassN [hOne hZero]]] :=
  @euclidean_whitney_closed_open_separation R n n C W hC hW hCW.
have hNormContinuous : continuous
    (fun x : XT => (psi x : real_norm_metric_space hNR)).
  move=> x.
  exact: (@norm_class_zero_continuous_at R X R^o NX (fun t : R^o => `|t|)
    hNX hNR setT psi x (norm_class_continuous hClassN) Logic.I).
have hContinuous : continuous (fun x : XT => (psi x : R^o)).
  move=> x.
  exact: (@continuous_comp XT (real_norm_metric_space hNR) R^o
    (fun x => psi x) (fun t => t) x (hNormContinuous x)
    (@scalar_norm_real_identity_continuous R (psi x))).
have [r [V [f [hr [hV hRetraction]]]]] :=
  @scalar_class_dimension_regular_level_retraction R n psi 0 1
    hN (@ltr01 R) hClassN.
have /andP [hPositive hBelow] := hr.
have hClass : norm_class_one NX NX V f.
  apply: (norm_class_firstP hNX hNX V f).1.
  exact: (norm_class_lower hN (norm_retraction_class hRetraction)).
have hLevel x (hx : psi x = r) : V x /\ f x = x.
  split.
  - exact: (@norm_retraction_subset R X NX hNX V [set x | psi x = r]
      f n hRetraction x hx).
  - exact: (@norm_retraction_fixed R X NX hNX V [set x | psi x = r]
      f n hRetraction x hx).
have hRange x (hx : V x) : psi (f x) = r.
  exact: (@norm_retraction_range R X NX hNX V [set x | psi x = r]
    f n hRetraction x hx).
pose D : set XT := [set x | r <= psi x].
exists D; split.
- exact: (@retraction_superlevel_closed R XT psi r hContinuous).
- split.
  + exact: (@retraction_superlevel_contains_interior R XT psi r C
      hContinuous hBelow hOne).
  + split.
    * exact: (@retraction_superlevel_inside R XT psi r W hPositive hZero).
    * exists (D `|` V), (metric_threshold_retraction R X psi r f).
      exact: (@class_one_threshold_neighbourhood_retraction R X NX hNX
        psi r V f hContinuous hV hClass hLevel hRange).
Qed.

(** Source for [euclidean_retract_separation]: the entire
    separation assertion of 4.1.29, p. 387, in every natural ambient
    dimension. In R^0 every subset is open, so D=C and the actual
    identity retraction supply the omitted dimensional boundary. *)
Theorem euclidean_retract_separation (R : realType) n
    (C W : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) :
  closed C -> open W -> C `<=` W ->
  exists D,
    closed D /\ C `<=` interior D /\ D `<=` W /\
    is_metric_local_lipschitz_neighbourhood_retract R
      (real_norm_metric_space
        (inner_norm_real_norm (@euclidean_inner_productP R n))) setT D.
Proof.
case: n C W=> [|n] C W hC hW hCW.
- have hOpenC : open C.
    case: (pselect (exists c, C c))=> [[c hc]|hEmpty].
    * have hWhole : C = setT.
        apply: funext=> x; apply: propext; split; first by move=> _.
        move=> _; have hSame : x = c :=
          eq_trans (@coordinate_zero R x) (esym (@coordinate_zero R c)).
        by rewrite hSame.
      by rewrite hWhole; exact: openT.
    * have hNone : C = set0.
        apply: funext=> x; apply: propext; split; last by move=> [].
        move=> hx; exfalso; apply: hEmpty; by exists x.
      by rewrite hNone; exact: open0.
  exists C; split; first exact: hC.
  split.
  + by rewrite ((interior_id C).1 hOpenC).
  + split; first exact: hCW.
    exact: open_metric_local_lipschitz_neighbourhood_retract hOpenC.
- exact: (@positive_euclidean_retract_separation R n.+1 C W
    (ltn0Sn n) hC hW hCW).
Qed.
