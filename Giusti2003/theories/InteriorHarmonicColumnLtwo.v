(** Giusti (2003), section 10.2, (10.29)–(10.31).
    The value of each homogeneous directional derivative has a
    quadratic bound from the full moment of the homogeneous gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateMetric EuclideanHomCompositionBound HomSpaceTopology FiniteCoordinates
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness Hom CoveringFamilyUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms ConstantEllipticHarmonic
  EllipticDirectionalDerivative EllipticHarmonicDirectional EllipticLocalMeasurability
  EllipticTestGradient EllipticL2 EllipticL2Domination CurrentMapDifferential
  NormRegularity NormRegularityOperations EuclideanLebesgueDimensions MeasureUP
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction
  MeasureRestriction MeasureIntegralUP SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP.
From Giusti2003 Require Import InteriorHarmonicGradientDecay.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorHarmonicColumnLtwo.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Variables (U : set X) (A : S_m H R^o 2) (f : X -> Y).
Hypothesis hHarm : is_constant_elliptic_harmonic U A f.
Local Notation D := (@current_map_differential R m k U f).
Local Notation e := (@coordinate_basis R m).
Local Notation v i := (@elliptic_directional_derivative R m k U (e i) f).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation B b t := (metric_open_ball b t).
Local Notation hmu b t := (measure_restrict_is_measure hm (B b t)).
Local Notation mu b t := (measure_restrict Leb (B b t)).
Local Notation I b t f b0 := (is_measure_integral (mu b t) (real_total_integrand f) b0%:E).
Local Notation L b t i := (elliptic_ball_l2_norm b t (partial_function_total (v i : E -> YT))).

Theorem giusti_10_29_interior_harmonic_column_ltwo (b : E) r a :
  B b r `<=` [set x : E | U x] -> I b r (fun x => (NH (D x))^+2) a ->
  forall i, is_constant_elliptic_harmonic U A (v i) /\ (L b r i <= (Num.sqrt a)%:E)%E.
Proof.
move=> hU ha i.
have hv := @elliptic_harmonic_directional R m k U A (e i) f hHarm.
split; first exact hv.
have hDF := @elliptic_gradient_hilbert_continuous R m k U f (hHarm.1 1%N).
have hFM := @elliptic_restricted_continuous_field_measurable R m H _ hH U (B b r) D hU hDF.
have [_ hL] := @giusti_10_28_ltwo_norm_of_square_moment R E H _ hH (mu b r) (hmu b r) D a hFM ha.
have hVC := @norm_class_continuous R X Y _ _ _ _ U (v i) 0%N (hv.1 0%N).
have hVM := @elliptic_restricted_continuous_field_measurable R m Y _ hY U (B b r) (v i) hU hVC.
have hDom : measure_almost_everywhere (mu b r) [set x : E | exists y w,
    partial_function_graph (partial_function_total (v i : E -> YT)) x y /\
    partial_function_graph (partial_function_total (D : E -> HT)) x w /\ NY y <= 1*NH w].
  apply: (@measure_almost_everywhere_mono R E (mu b r) (hmu b r) _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hm (B b r)))=> x hx.
  exists (v i x),(D x); split; first by [].
  split; first by [].
  rewrite (@elliptic_directional_derivativeE R m k U (e i) f x (hU x hx)) mul1r.
  have h := @hom_operator_norm_bound R X Y _ _ hX hY m e (@coordinate_basisP R m) (D x) (e i).
  rewrite euclidean_coordinate_unit_norm mulr1 in h.
  exact: le_trans h (@euclidean_operator_le_hilbert_norm R m k (D x)).
have [q [hq [_ hqA]]] := @elliptic_l2_domination_finite R E Y H _ _ hY hH
  (mu b r) (hmu b r) (partial_function_total (v i : E -> YT))
  (partial_function_total (D : E -> HT)) 1 (Num.sqrt a) ltr01 hVM hFM hL hDom.
change (L b r i = q%:E) in hq.
rewrite hq lee_fin.
by rewrite mul1r in hqA.
Qed.
End InteriorHarmonicColumnLtwo.
