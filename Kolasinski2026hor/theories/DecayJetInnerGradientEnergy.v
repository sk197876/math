(** Kolasiński, Lemma 10.5, equation (diff-L2).
    Restrict the comparison gradient bound to the ball where
    Lemma 6.24 is applied. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  Hom InnerNorm InnerNormInequalities InnerMetric HilbertFormCompactness RealNormUP
  CoveringFamilyUP CurrentMapDifferential NormDifferentialUP NormDifferentialSubtraction
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureRestrictionSupport AdmissibleDeformationRectifiableRestriction
  MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP TotalScalarLpFiniteSeminorm
  PartialFunctionBasic EllipticL2.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import DecayCommonComparisonFamily DecayComparisonRestriction
  DecayComparisonSobolevRestriction EnergyHessianMeasuredFields DecayJetGradientL2Transport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetInnerGradientEnergy.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm HP).
Local Notation GX := (inner_norm_real_norm IP).
Local Notation GY := (inner_norm_real_norm JP).
Local Notation T := (inner_metric_space IP).
Local Notation TH := (inner_metric_space HP).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation B r := (@metric_open_ball R T (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation measured := (@euclidean_lebesgue_is_measure R m).
Local Notation measured_on r := (measure_restrict_is_measure measured (U r)).
Local Notation length A := (fun x : T => NH (A x)).
Local Notation L2 r f := (total_scalar_lp (mu r) (2:R)%:E f).
Local Notation norm2 r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E f).
Variables (Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o).
Variables (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H).
Local Notation solution r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).
Local Notation grad r := (D r (v r)).

Theorem mk2_10_5_inner_gradient_energy (b r a E : R) :
  b <= r -> r <= a -> solution r -> solution a ->
  L2 r (length (fun x => grad r x-grad a x)) ->
  norm2 r (length (fun x => grad r x-grad a x)) <= E ->
  let d := fun x => v r x-v a x in
  (elliptic_ball_l2_norm (0%R:T) b
    (partial_function_total (fun x : T => (@current_map_differential R m l (B b) d x : TH))) <= E%:E)%E.
Proof.
move=> br ra local large raw_L2 raw_bound.
pose d := fun x => v r x-v a x.
change ((elliptic_ball_l2_norm (0%R:T) b
    (partial_function_total (fun x : T => (@current_map_differential R m l (B b) d x : TH))) <= E%:E)%E).
have ba := le_trans br ra.
have [r_sm [_ [r_W [_ [r_eq _]]]]] := local.
have [a_sm [_ [a_W [_ [a_eq _]]]]] := large.
have [r_sob [_ r_diff]] := @mk2_9_23_restrict_smooth_comparison R m l (v r) dG r b br r_sm r_W r_eq.
have [a_sob [_ a_diff]] := @mk2_9_23_restrict_smooth_comparison R m l (v a) dG a b ba a_sm a_W a_eq.
have raw_meas := @mk2_6_16_measurable_hom_subtract R m l T (mu b) (measured_on b)
  (grad r) (grad a) r_sob.2.1 a_sob.2.1.
have [inner_L2 innermost] :=
  @gt_ball_lp_restriction R m (0:T) 2 b r (length (fun x => grad r x-grad a x))
    (ler1n R 2) br raw_L2.
have gradient x : U b x -> D b d x=grad r x-grad a x.
  move=> Bx; apply: current_map_differential_unique.
  exact: (norm_differential_subtract GX GY (r_diff x Bx) (a_diff x Bx)).
have ae : measure_almost_everywhere (mu b) [set x | grad r x-grad a x=D b d x].
  apply: (@measure_almost_everywhere_mono R T (mu b) (measured_on b) (U b) _ _
    (@measure_restrict_almost_everywhere_set R T Leb measured (U b)))=> x Bx.
  change (grad r x-grad a x=D b d x).
  exact: esym (gradient x Bx).
have same_ball : B b=U b.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE.
rewrite /elliptic_ball_l2_norm same_ball.
rewrite (@mk2_10_5_elliptic_l2_transport R T H _ HP (mu b) (fun x => grad r x-grad a x) (D b d)
  (measured_on b) raw_meas inner_L2 ae) lee_fin.
exact (le_trans innermost raw_bound).
Qed.

End DecayJetInnerGradientEnergy.
