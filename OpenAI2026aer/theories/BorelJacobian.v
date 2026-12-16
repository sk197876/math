(** OpenAI (2026), Lemma 2.3(3), blueprint lt:jacobian.
    Borel measurability of the integrand in the area formula. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets cardinality functions reals constructive_ereal ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom HilbertFormCompactness NormDifferentialUP NormClassOneUP
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition
  HausdorffMeasure MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence ExtendedRealOrderTopology
  BorelFunctionUP BorelFunctionBasic TopologicalBorel MetricSubsetBackground.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds.
From OpenAI2026aer Require Import FibreCount.
From Federer Require Import RealMetricBackground HomSpaceTopology HomOperatorNorm
  HomInner HomInnerCoordinates FiniteCoordinates NormClassZeroTopology FiniteNormEquivalence
  EuclideanLinearJacobian MeasurableDensityProduct MeasurableRealEmbedding
  BorelProductMaps ExtendedRealCountableBaseSealed BorelContinuousRegion.
From Allard Require Import AllardHomInnerProduct AllardImageVarifoldMaps.
From OpenAI2026aer Require Import LocalArea.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BorelJacobian.
Variables (R : realType) (n m : nat).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space hB).
Local Notation G := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation H := (@hausdorff_measure R X m).
Local Notation N := (inner_norm hB).
Local Notation pt := (@grassmann_bundle_point R n m).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pt @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Variables (p : X -> X) (D : X -> Hom E E).
Local Notation J := (@image_bundle_jacobian R n m D).
Local Notation HN := (inner_metric_space
  (hom_inner_productP hB hB (@coordinate_basisP R n))).
Hypothesis smooth : is_norm_class_one_field N N U p D.
Hypothesis op : open U.

(** Source for [aer_class_one_continuous_at]: Federer (1969),
    3.1.1, p. 210. Use the neighbourhoods of the inner metric. *)
Lemma aer_class_one_continuous_at (a : X) : U a -> {for a, continuous p}.
Proof.
move=> ua Z hz.
have zn := (@inner_real_norm_same_nbhs R E _ hB (p a) Z).1 hz.
have pre := @norm_class_zero_continuous_at R E E N N
  (inner_norm_real_norm hB) (inner_norm_real_norm hB)
  U p a (norm_class_one_zero smooth) ua Z zn.
exact ((@inner_real_norm_same_nbhs R E _ hB a (p @^-1` Z)).2 pre).
Qed.

(** Source for [aer_differential_continuous_at]: Federer (1969),
    3.1.1, p. 210, and Allard (1972), 3.2(1), p. 430.
    The differential is continuous at each point of U in the
    Hilbert–Schmidt norm. *)
Lemma aer_differential_continuous_at (a : X) :
  U a -> {for a, continuous (fun x : X => (D x : HN))}.
Proof.
move=> ua Z hz.
have [r hr bound] := proj1 (hom_space_nbhs_operator (D a : HN) Z) hz.
have half : 0 < r / 2 by rewrite divr_gt0.
have [d [hd nearD]] := @norm_class_one_continuity _ _ _ _ _ _ _ _ smooth a ua (r / 2) half.
have ball : nbhs a [set x : X | mdist a x < d].
  apply: (proj2 (metricType_numDomainType.nbhs_mdistP a _)).
  by exists d.
have inside := open_nbhs_nbhs (conj op ua).
apply: (filterS _ (filterI inside ball))=> x [ux dx].
apply: bound.
have len : N (x-a) < d by move: dx; rewrite /= inner_metric_distanceE -inner_normN opprB.
have xa : a + (x-a) = x by rewrite addrC subrK.
apply: (@le_lt_trans _ _ (r/2)); last lra.
apply: hom_operator_norm_least; first exact: ltW.
move=> v; have ax : U (a + (x-a)) by rewrite xa.
by have := nearD _ ax len v; rewrite xa.
Qed.
(** Source for [aer_jacobian_continuous_at]: blueprint lt:jacobian,
    item:lt:jac:count. Restrict both linear maps to the bundle
    over U and apply Allard (1972), 3.2(1), p. 430. *)
Lemma aer_jacobian_continuous_at (z : GB) :
  U (pt z) -> {for z, continuous (fun q : GB => (J q : real_line_metric R))}.
Proof.
move=> uz.
pose B := pt @^-1` U.
have ob : open B := (continuousP pt).1 (@grassmann_bundle_point_continuous R n m) U op.
apply: (@open_set_type_continuous_at GB _ B _ z ob uz).
pose i := (set_val : set_type B -> GB).
have ci : continuous i by exact: initial_continuous.
have df : continuous (fun q : set_type B => (D (pt (i q)) : HN)).
  move=> q.
  have uq : U (pt (i q)) := set_valP q.
  exact (@continuous_comp _ X HN (pt \o i) (fun x => (D x : HN)) q
    (continuous_comp (ci q) (@grassmann_bundle_point_continuous R n m (i q)))
    (@aer_differential_continuous_at _ uq)).
have plane : continuous (fun q : set_type B => (set_val (i q).2 : HN)).
  apply: (@continuous_function_composition _ GB HN i (fun q => (set_val q.2 : HN)) ci).
  apply: (@continuous_function_composition GB G HN (fun q => q.2)
    (fun T => (set_val T : HN)) (@grassmann_bundle_plane_continuous R n m)).
  exact: metric_subset_inclusion_continuous.
exact: (jacobian_param_continuous df plane (fun q => projection_grassmannP (i q).2)).
Qed.
Local Open Scope ereal_scope.
Variable g : X -> extended_real_line R.
Hypotheses (bg : is_borel_function g) (g0 : forall y, 0 <= g y).

(** Source for [aer_borel_jacobian_weight]: blueprint lt:jacobian,
    eq:lt:jac:area. Extend the Jacobian by zero outside the bundle
    over U. Use the convention that zero times infinity is zero. *)
Lemma aer_borel_jacobian_weight :
  exists w : GB -> extended_real_line R, [ /\ is_borel_function w,
    forall z, 0 <= w z &
    forall z, U (pt z) -> w z = g (p (pt z)) * (J z)%:E ].
Proof.
pose B := pt @^-1` U.
have ob : open B := (continuousP pt).1 (@grassmann_bundle_point_continuous R n m) U op.
pose f q := if pselect (B q) then p (pt q) else (0%R : X).
pose j q := if pselect (B q) then (J q : real_line_metric R) else 0%R.
have bf : is_borel_function f.
  apply: (@borel_continuous_region_extension GB X B (p \o pt) 0%R (open_borel_set ob)).
  move=> q uq; exact (@continuous_comp GB X X pt p q
    (@grassmann_bundle_point_continuous R n m q) (@aer_class_one_continuous_at _ uq)).
have bj : is_borel_function j := @borel_continuous_region_extension GB _
  B (fun q => (J q : real_line_metric R)) 0%R (open_borel_set ob) aer_jacobian_continuous_at.
have pair := @borel_pair_function GB (extended_real_line R) (extended_real_line R)
  (g \o f) (fun q => (j q)%:E) _ _ (@ExtendedRealCountableBase.laws R)
  (@ExtendedRealCountableBase.laws R) (borel_function_composition bf bg)
  (borel_function_composition bj (continuous_borel_function (@real_extended_embedding_continuous R))).
exists (fun q => g (f q) * (j q)%:E); split.
- exact: (borel_function_composition pair (@extended_zero_product_borel R)).
- move=> q; apply: mule_ge0; first exact: g0.
  rewrite /j; case: (pselect (B q))=> hq; last exact: lexx.
  by rewrite lee_fin; exact: euclidean_linear_jacobian_nonnegative.
by move=> q uq; rewrite /f /j; case: (pselect (B q))=> // h; exfalso; exact: h uq.
Qed.

Variables (A : nat -> set X) (c : nat -> nat).

(** Source for [aer_area_formula]: blueprint lt:jacobian,
    item:lt:jac:count. The two nonnegative integrals may be
    infinite. Both use the same representation of V. *)
Theorem aer_area_formula :
  (m <= n)%N -> allard_local_varifold V -> aer_sheets V A c ->
  exists a, is_measure_integral V (partial_function_total
      (fun z : L => (g (p (pt (inc z))) * (J (inc z))%:E : extended_real_line R))) a /\
    is_measure_integral H (partial_function_total (fun y =>
      (g y * @aer_fibre_count R X X p A c y : extended_real_line R))) a.
Proof.
move=> mn var sheets.
have [w [bw w0 form]] := aer_borel_jacobian_weight.
have [a [source target]] := @aer_local_area R n m U V A c p D mn op var sheets smooth
  g w bw w0 g0 (fun x T ux => @form (x,T) ux).
exists a; split=> //.
apply: (@measure_integral_graph_equivalent R L V _ _ _ _ source).
move=> z t; rewrite partial_function_precompose_total /=.
by rewrite (form _ (set_valP z)).
Qed.
End BorelJacobian.
