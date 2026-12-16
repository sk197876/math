(** Menne (2013), Lemma 3.6, p. 725. Subtract an affine
    function from a weak solution and a constant from its gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanStiefelInnerSplitting EuclideanCoordinateMetric
  InnerNorm InnerNormInequalities InnerMetric InnerNormedTopology EuclideanLebesgueDimensions EuclideanBallVolume
  RealNormUP NormMetric Hom FiniteCoordinates SphereIntegralParametric
  NormDifferentialUP NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialDirectional NormFiniteLinearBound HilbertFormCompactness
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasureLpAlmostEquality PartialFunctionBasic TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  SobolevLipschitzProduct PotentialMorreyMollification.
From Giusti2003 Require Import BoundaryWeakDerivativeAgreement.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AffineBallWeakData.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ex := (@coordinate_basis R m).
Variables (a : T) (r : R).
Local Notation U := [set x : T | NX (x-a) < r].
Local Notation hU := (@gt_ball_norm_domain_interior R m a r).
Local Notation hM := (@gt_ball_lebesgue_measurable R m a r).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation Lp p := (total_scalar_lp mu p%:E).
Local Notation W j := (has_weak_derivative hU (gt_one_coordinate_multiindex j)).

Theorem menne_3_6_affine_ball_weak_data p c (A : Hom X R^o) :
  (0 < m)%N -> 0 < r -> 1 < p ->
  Lp p (fun x => A x+c) /\ forall j,
    Lp p (fun _ => A (ex j)) /\ W j (fun x => A x+c) (fun _ => A (ex j)).
Proof.
move=> hm0 hr hp.
pose f (x : X) := A x+c.
have hB := @norm_finite_linear_bounded R X R^o NX NS GX GS m ex
  (@coordinate_basisP R m) A.
have [C [hC hCont]] : exists C : R, 0 <= C /\ forall x, `|A x| <= C*NX x := hB.
pose M := `|c|+C*(r+NX a).
have hM0 : 0 <= M := addr_ge0 (normr_ge0 c)
  (mulr_ge0 hC (addr_ge0 (ltW hr) (inner_norm_nonnegative hX a))).
have hBound x : U x -> `|f x| <= M.
  move=> hx; rewrite /f /M.
  have e : x=x-a+a by rewrite subrK.
  have hN : NX x <= r+NX a.
    have hT := inner_norm_triangle hX (x-a) a.
    rewrite subrK in hT.
    exact: le_trans hT (lerD (ltW hx) (lexx _)).
  have h := le_trans (hCont x) (ler_wpM2l hC hN).
  rewrite [A x+c]addrC.
  exact (le_trans (ler_normD c (A x)) (lerD (lexx _) h)).
have hLip x y : U x -> U y -> `|f x-f y| <= C*NX (x-y).
  move=> _ _; rewrite /f opprD addrACA subrr addr0.
  have he : A (x-y)=A x-A y by rewrite -!hom_as_linearE linearB.
  rewrite -he; exact: hCont.
have hDiff x : U x -> has_norm_differential NX NS U f x A.
  move=> hx.
  have hd := @norm_differential_linear R X R^o NX NS GX GS U x A (@gt_ball_norm_domain_interior R m a r x hx) hB.
  have hc := @norm_differential_constant R X R^o NX NS GX GS U x c (@gt_ball_norm_domain_interior R m a r x hx).
  by move: (@norm_differential_add R X R^o NX NS GS U A (fun _ => c) x A 0 hd hc); rewrite addr0.
pose mass := @euclidean_unit_ball_volume R m*r^+m.
have hMass : mu setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U = [set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hMass0 : 0 <= mass := mulr_ge0 (ltW (euclidean_unit_ball_volumeE R m).2) (exprn_ge0 _ (ltW hr)).
have hAll j : Lp p f /\ Lp p (fun _ => A (ex j)) /\ W j f (fun _ => A (ex j)).
  have [b [hF [hb [_ [hAE hW]]]]] :=
    @gt_7_3_lipschitz_classical_first_weak_derivative R m U hU hM j f p mass M C
      hp hMass0 hMass hM0 hC hBound hLip.
  have he : measure_almost_everywhere mu [set x : T | b x=A (ex j)].
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x [hx [D [hD hE]]].
    have e := @norm_differential_unique R X R^o NX NS GX GS U f x D A hD (hDiff x hx).
    by change (b x=A (ex j)); rewrite hE e.
  have hEa : measure_almost_equal mu (total_scalar_function b) (total_scalar_function (fun _ => A (ex j))).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ he)=> x hx.
    by exists (b x); split=> //; rewrite hx.
  have hp0 := (@total_scalar_lp_finite_equivalence R T mu hm p b).1 hb.
  have hBConst := @measure_lp_function_almost_equal R T R^o NS GS mu hm p _ _ hp0 hEa.
  split; first exact hF.
  split; first exact: ((@total_scalar_lp_finite_equivalence R T mu hm p _).2 hBConst).
  have hRefl : measure_almost_everywhere mu [set x : T | f x=f x].
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ (measure_almost_everywhere_true hm)).
    by move=> x _.
  exact (@giusti_10_3_weak_derivative_almost_agreement R m U hU hM 1%N
    (gt_one_coordinate_multiindex j) f f b (fun _ => A (ex j)) hW
    hRefl he).
split; last by move=> j; exact: (hAll j).2.
exact: (hAll (Ordinal hm0)).1.
Qed.
End AffineBallWeakData.
