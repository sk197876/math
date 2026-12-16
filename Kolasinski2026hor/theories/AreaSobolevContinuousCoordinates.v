(** MK2, Lemma 7.6. Use the local Sobolev--Morrey theorem to
    represent the function and its gradient, and identify the
    representatives as a class-one function and its derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import RealPower GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormedTopology InnerMetric HilbertFormCompactness Hom
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormRegularity
  NormClassHigherLocal NormClassHigherDerivative NormClassHigherRestriction
  NormClassZeroScalarProduct NormOpenDomainLaws
  EuclideanLebesgueDimensions FiniteCoordinates EllipticRadiusCutoff CompactSupportFunctionUP
  MeasureUP MeasureRestriction RestrictedApproximateTangent MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction PartialFunctionBasic
  MeasureLpAlmostEquality TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevGradientLength SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction
  BoundaryWeakDerivativeAgreement SobolevContinuousWeakDerivative.
From Federer Require Import RealPower.
From GT2001 Require Import PotentialMorreyWeakLocal.
From Menne2013 Require Import QuadraticFieldHigherIntegrability.
From MK2 Require Import ContinuousSobolevPlateau.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AreaSobolevContinuousCoordinates.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation C0 W f := (norm_class_zero NX NS W f).
Local Notation C1 W f D := (is_norm_class_one_field NX NS W f D).
Local Notation Weak a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation ex := (@coordinate_basis R m).

Theorem mk2_7_6_holder_weak_hessian_coordinate (a : T) (s r p : R)
    (u : X -> R^o) (f : 'I_m -> X -> R^o) (w : 'I_m -> 'I_m -> X -> R^o) :
  (0 < m)%N -> m%:R < p -> 0 < s -> s < r ->
  L (B a r) (2:R) u ->
  (forall i, L (B a r) (2:R) (f i) /\ Weak a r i u (f i)) ->
  (forall i j, L (B a r) p (w i j) /\ Weak a r j (f i) (w i j)) ->
  exists (v : X -> R^o) (D : X -> Hom X R^o),
    C1 (B a s) v D /\
    measure_almost_everywhere (mu (B a s)) [set x : T | v x=u x] /\
    (forall i, measure_almost_everywhere (mu (B a s)) [set x : T | D x (ex i)=f i x]) /\
    forall i, exists A, 0 <= A /\ forall x y, B a (s/2) x -> B a (s/2) y ->
      `|D x (ex i)-D y (ex i)| <= A*real_power (NX (x-y)) (1-m%:R/p).
Proof.
move=> hm0 hmP hs hsr hu hf hw.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have hr := lt_trans hs hsr.
pose t := (s+r)/2.
have hst : s < t by rewrite /t; lra.
have ht := lt_trans hs hst.
have htr : t < r by rewrite /t; lra.
pose U := B a s.
pose V := B a t.
pose W := B a r.
have hVW : V `<=` W by move=> x hx; exact: lt_trans hx htr.
have hUV : U `<=` V by move=> x hx; exact: lt_trans hx hst.
have hVM := @gt_ball_lebesgue_measurable R m a t.
have hUM := @gt_ball_lebesgue_measurable R m a s.
have hfP i : L W p (f i).
  exact: (@menne_3_6_quadratic_coordinate_higher_integrability R m a p r
    (f i) (w i) hm0 hmP hr (hf i).1 (hw i)).
have huP : L W p u.
  apply: (@menne_3_6_quadratic_coordinate_higher_integrability R m a p r u f hm0 hmP hr hu).
  by move=> i; split; [exact: hfP|exact: (hf i).2].
have [C [hC hMorrey]] := @gt_7_19_weak_ball_local_holder R m p hm0 hmP.
have [v [hv0 [hvRep _]]] := @hMorrey a t r u f ht htr huP
  (fun i => conj (hfP i) (hf i).2).
have hF i : exists g : X -> R^o, C0 V g /\
    measure_almost_everywhere (mu V) [set x : T | g x=f i x] /\
    forall x y, B a (t/2) x -> B a (t/2) y ->
      `|g x-g y| <= C*real_power (NX (x-y)) (1-m%:R/p)*
        finite_total_scalar_lp_norm (mu V) p%:E (fun z => NX ([ffun j => w i j z] : X)).
  have [g [hg [hRep hH]]] := @hMorrey a t r (f i) (w i) ht htr (hfP i) (hw i).
  by exists g.
have [g hg] := choice hF.
have hTransfer (b b' : X -> R^o) : L W p b ->
    measure_almost_everywhere (mu V) [set x : T | b' x=b x] ->
    L V p b'.
  move=> hb hAE.
  have hL := (@gt_ball_lp_restriction R m a p t r b (ltW hp) (ltW htr) hb).1.
  have hAgree : measure_almost_equal (mu V) (total_scalar_function b) (total_scalar_function b').
    apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ hAE)=> x hx.
    by exists (b x); split=> //; rewrite hx.
  have hh := (@total_scalar_lp_finite_equivalence R T (mu V) (hm V) p b).1 hL.
  apply: (@total_scalar_lp_finite_equivalence R T (mu V) (hm V) p b').2.
  exact: (@measure_lp_function_almost_equal R T R^o NS GS (mu V) (hm V) p _ _ hh hAgree).
have hvP := hTransfer u v huP hvRep.
have hgP i := hTransfer (f i) (g i) (hfP i) (hg i).2.1.
have hAE (b b' : X -> R^o) :
    measure_almost_everywhere (mu V) [set x : T | b x=b' x] ->
    measure_almost_everywhere (mu V) [set x : T | b' x=b x].
  move=> h; apply: (@measure_almost_everywhere_mono R T (mu V) (hm V) _ _ _ h)=> x hx.
  exact: esym hx.
have hWeak i : C0 V (g i) /\ L V p (g i) /\ Weak a t i v (g i).
  split; first exact (hg i).1.
  split; first exact: hgP.
  have hBase := @giusti_10_3_weak_derivative_restrict R m V W (hB a t) (hB a r) hVW
    1%N (gt_one_coordinate_multiindex i) _ _ (hf i).2.
  exact (@giusti_10_3_weak_derivative_almost_agreement R m V (hB a t) hVM
    1%N (gt_one_coordinate_multiindex i) _ _ _ _ hBase (hAE _ _ hvRep) (hAE _ _ (hg i).2.1)).
have [vv [D [hD [hvEq hDEq]]]] := @mk2_7_6_continuous_weak_gradient_on_ball
  R m a s t p v g hs hst hp hv0 hvP hWeak.
have eM : measure_restrict (mu V) U=mu U.
  by rewrite measure_restrict_intersection setIidr.
have hRest (b b' : X -> R^o) : measure_almost_everywhere (mu V) [set x : T | b x=b' x] ->
    measure_almost_everywhere (mu U) [set x : T | b x=b' x].
  move=> h; rewrite -eM.
  exact: (@measure_restrict_almost_everywhere R T (mu V) (hm V) U _ h).
have hOn (b b' : X -> R^o) (h : forall x, U x -> b x=b' x) :
    measure_almost_everywhere (mu U) [set x : T | b x=b' x].
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _
    (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
  exact (h x hx).
exists vv,D; split; first exact hD.
split.
- have hBoth := @measure_almost_everywhere_and R T (mu U) (hm U) _ _ (hOn _ _ hvEq) (hRest _ _ hvRep).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hBoth)=> x [h1 h2].
  exact (etrans h1 h2).
split.
  move=> i.
  have hBoth := @measure_almost_everywhere_and R T (mu U) (hm U) _ _
    (hOn _ _ (fun x hx => hDEq x i hx)) (hRest _ _ (hg i).2.1).
  apply: (@measure_almost_everywhere_mono R T (mu U) (hm U) _ _ _ hBoth)=> x [h1 h2].
  exact (etrans h1 h2).
move=> i.
pose N := finite_total_scalar_lp_norm (mu V) p%:E (fun z => NX ([ffun j => w i j z] : X)).
have hLP : L V p (fun z => NX ([ffun j => w i j z] : X)).
  apply: (@gt_sobolev_gradient_length_lp R T m (mu V) (hm V) p (ltW hp))=> j.
  have e : (fun z : T => [ffun l => w i l z] j) = w i j by apply: funext=> z; rewrite ffunE.
  rewrite e; exact: (@gt_ball_lp_restriction R m a p t r _ (ltW hp) (ltW htr) (hw i j).1).1.
have hN : 0 <= N := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws (hm V) p%:E) hLP.
exists (C*N); split; first exact: mulr_ge0 hC hN.
move=> x y hx hy.
have hSub z : B a (s/2) z -> B a s z /\ B a (t/2) z.
  move=> hz; split; apply: lt_le_trans hz _.
  - rewrite ler_pdivrMr ?ltr0n //; lra.
  have h2 : (0:R) <= (2:R)^-1 by rewrite invr_ge0 ler0n.
  exact (ler_wpM2r h2 (ltW hst)).
have [hxU hxV] := hSub x hx.
have [hyU hyV] := hSub y hy.
rewrite (hDEq x i hxU) (hDEq y i hyU).
by rewrite mulrAC; exact: (hg i).2.2 x y hxV hyV.
Qed.
Theorem mk2_7_6_continuous_weak_hessian_coordinate (a : T) (s r p : R)
    (u : X -> R^o) (f : 'I_m -> X -> R^o) (w : 'I_m -> 'I_m -> X -> R^o) :
  (0 < m)%N -> m%:R < p -> 0 < s -> s < r ->
  L (B a r) (2:R) u ->
  (forall i, L (B a r) (2:R) (f i) /\ Weak a r i u (f i)) ->
  (forall i j, L (B a r) p (w i j) /\ Weak a r j (f i) (w i j)) ->
  exists (v : X -> R^o) (D : X -> Hom X R^o),
    C1 (B a s) v D /\
    measure_almost_everywhere (mu (B a s)) [set x : T | v x=u x] /\
    forall i, measure_almost_everywhere (mu (B a s)) [set x : T | D x (ex i)=f i x].
Proof.
move=> hm hp hs hsr hu hf hw.
have [v [D [hv [hRep [hD _]]]]] := @mk2_7_6_holder_weak_hessian_coordinate
  a s r p u f w hm hp hs hsr hu hf hw.
by exists v,D.
Qed.
End AreaSobolevContinuousCoordinates.
