(** Giusti (2003), Lemma 3.4, p. 96. The value errors and the
    signed partial errors of the reflected approximants tend to
    zero in the full ball. Apply the weak closure theorem to
    their signed integration-by-parts identities. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormedTopology
  EuclideanLebesgueDimensions FiniteCoordinates EuclideanBallVolume OrthogonalMaps
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality
  ClassOneWeakHarmonic CoveringFamilyUP RealPower RealScalarOrderLimits ExtendedRealOrderLimit.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  SobolevLpWeakClosure SobolevLocalIntegrability.
From Giusti2003 Require Import BoundaryRoundPatchMeasure BoundaryLocalWeakDerivativeUnique BoundaryWeakDerivativeAgreement.
From Giusti2003 Require Import BoundaryReflectionGeometry BoundaryReflectionAlmost BoundaryReflectionLipschitzWeak BoundaryReflectionLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionLimit.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation E := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_3_4_flat_reflection R n).
Local Notation fold := (@giusti_3_4_flat_fold R n).
Variables (r p : R).
Hypotheses (hr : 0 < r) (hp : 1 < p).
Local Notation B := [set x : E | NX x < r].
Local Notation U := [set x : E | NX x < r /\ 0 < x ord0].
Local Notation C := [set x : E | NX x < r /\ 0 <= x ord0].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation hB := (@giusti_10_3_round_patch_interior R n r).
Local Notation L W f := (total_scalar_lp (mu W) p%:E f).
Local Notation N W f := (finite_total_scalar_lp_norm (mu W) p%:E f).
Local Notation Elt f u j := (fun x : E => f j x-u x).
Local Notation Lim W f u := (extended_order_limit (fun j => (N W (Elt f u j))%:E) 0).
Local Notation d i := (gt_one_coordinate_multiindex i).
Local Notation W i u v := (has_weak_derivative hB (d i) u v).

Local Definition reflect (s : R) (u : E -> R) (x : E) : R :=
  (if x ord0 < 0 then s else 1)*u (fold x).

Local Lemma reflected_lp s f :
  `|s| = 1 -> L U f -> L B (reflect s f) /\
  N B (reflect s f) = real_power 2 p^-1 * N U f.
Proof.
move=> hs hf.
have hBM := @giusti_10_3_round_patch_measurable R n r.
have hInv x : B (Q x) <-> B x.
  by rewrite /= (@orthogonal_map_norm R _ _ _ _ hX hX Q (@giusti_3_4_flat_reflection_orthogonal R n) x).
have hUM := (@giusti_10_3_round_half_patch_measure R n r hr).2.
have eU : [set x : E | 0 < @coordinate_head R n x] `&` B = U.
  by apply/seteqP; split=> x [h1 h2]; split.
rewrite eU in hUM.
have [_ [a [ha hA]]] := hUM.
have eRef : B `&` [set x : E | 0 < x ord0] = U.
  by apply/seteqP; split=> x [h1 h2]; split.
have hA' : (mu (B `&` [set x : E | 0 < x ord0])) setT = a%:E by rewrite eRef.
have hf' : L (B `&` [set x : E | 0 < x ord0]) f by rewrite eRef.
exact: (@giusti_3_4_reflection_lp R n B p a hBM hInv hp ha hA' f s hf' hs).
Qed.

Local Lemma reflected_errors s (u : E -> R) (f : nat -> E -> R) :
  `|s| = 1 -> (forall j, L U (Elt f u j)) -> Lim U f u ->
  (forall j, L B (Elt (fun j => reflect s (f j)) (reflect s u) j)) /\
  Lim B (fun j => reflect s (f j)) (reflect s u).
Proof.
move=> hs hF hL.
have eq j : reflect s (Elt f u j) = Elt (fun j => reflect s (f j)) (reflect s u) j.
  by apply: funext=> x; rewrite /reflect mulrBr.
have hMul j := @reflected_lp s (Elt f u j) hs (hF j).
split; first by move=> j; rewrite -eq; exact: (hMul j).1.
have eN j : N B (Elt (fun j => reflect s (f j)) (reflect s u) j) =
    real_power 2 p^-1 * N U (Elt f u j) by rewrite -eq; exact: (hMul j).2.
have h := @real_scalar_order_limit R (fun j => N U (Elt f u j)) 0 (real_power 2 p^-1) hL.
rewrite mulr0 in h.
have e : (fun j => (N B (Elt (fun j => reflect s (f j)) (reflect s u) j))%:E) =
    (fun j => (real_power 2 p^-1 * N U (Elt f u j))%:E) by apply: funext=> j; rewrite eN.
by rewrite e.
Qed.

Theorem giusti_3_4_reflect_weak_partial_of_lipschitz_approximation
    (i : 'I_m) (u w : E -> R) (u_j w_j : nat -> E -> R) :
  L U u -> L U w -> (forall j, L U (u_j j) /\ L U (w_j j)) ->
  Lim U u_j u -> Lim U w_j w ->
  (forall j, exists b c : R, 0 <= b /\ 0 <= c /\
    (forall x, C x -> `|u_j j x| <= b) /\
    (forall x y, C x -> C y -> `|u_j j x-u_j j y| <= c*NX (x-y))) ->
  (forall j, has_weak_derivative (@giusti_3_4_open_upper_interior R n r hr) (d i) (u_j j) (w_j j)) ->
  let v := (fun x => u (fold x)) in
  let z := @giusti_3_4_reflected_partial R n i w in
  L B v /\ L B z /\ W i v z /\
  N B v = real_power 2 p^-1 * N U u /\ N B z = real_power 2 p^-1 * N U w.
Proof.
move=> hu hw hj huL hwL hLip hWeak v z.
pose s := (if i == ord0 then (-1:R) else 1).
have hs : `|s| = 1 by rewrite /s; case: (i == ord0); rewrite ?normrN normr1.
have ev (f : E -> R) : reflect 1 f = fun x => f (fold x).
  by apply: funext=> x; rewrite /reflect; case: (x ord0 < 0); rewrite mul1r.
have ez (f : E -> R) : reflect s f = @giusti_3_4_reflected_partial R n i f.
  by apply: funext=> x; rewrite /reflect /s /giusti_3_4_reflected_partial; case: (x ord0 < 0); rewrite ?mul1r.
have [hV evN] : L B v /\ N B v = real_power 2 p^-1 * N U u.
  have h := @reflected_lp 1 u (@normr1 R) hu.
  by rewrite ev in h.
have [hZ ezN] : L B z /\ N B z = real_power 2 p^-1 * N U w.
  have h := @reflected_lp s w hs hw.
  by rewrite ez in h.
have hEr (a : R) (f : nat -> E -> R) g : `|a| = 1 -> (forall j, L U (f j)) -> L U g ->
    Lim U f g ->
    (forall j, L B (Elt (fun j => reflect a (f j)) (reflect a g) j)) /\
    Lim B (fun j => reflect a (f j)) (reflect a g).
  move=> ha hf hg hl; apply: reflected_errors ha _ hl=> j.
  exact: (@total_scalar_lp_subtract R E (mu U) (hm U) p%:E _ _ (hf j) hg).
have [hvE hvL] := @hEr 1 u_j u (@normr1 R) (fun j => (hj j).1) hu huL.
have [hzE hzL] := @hEr s w_j w hs (fun j => (hj j).2) hw hwL.
have hApprox j : W i (reflect 1 (u_j j)) (reflect s (w_j j)).
  have [b [c [hb [hc [hBnd hL]]]]] := hLip j.
  have [du [dV [hUj [hDu [hVj [hDV [hDerU [hDerV hAe]]]]]]]] :=
    @giusti_3_4_reflect_lipschitz_weak_partials R n r p hr hp (u_j j) b c i hb hc hBnd hL.
  have hEq : measure_almost_everywhere (mu U) [set x : E | du x=w_j j x].
    have hUM0 := (@giusti_10_3_round_half_patch_measure R n r hr).2.1.
    have hUM : measure_measurable Leb U.
      have eU : [set x : E | 0 < @coordinate_head R n x] `&` B = U.
        by apply/seteqP; split=> x [h1 h2]; split.
      by rewrite -eU.
    exact: (@giusti_10_3_local_weak_derivative_unique R m U (@giusti_3_4_open_upper_interior R n r hr)
      hUM 1%N (d i) (u_j j) du (w_j j) hDerU (hWeak j)).
  have hEqFull := @giusti_3_4_even_reflection_almost R n r _ hEq.
  have hEqV : measure_almost_everywhere (mu B) [set x : E | dV x=reflect s (w_j j) x].
    apply: (@measure_almost_everywhere_mono R E (mu B) (hm B) _ _ _
      (@measure_almost_everywhere_and R E (mu B) (hm B) _ _ hAe hEqFull))=> x [hx [_ hSame]].
    change (dV x=reflect s (w_j j) x).
    rewrite hx -ez /reflect.
    by rewrite (hSame : du (fold x)=w_j j (fold x)).
  have hBM := @giusti_10_3_round_patch_measurable R n r.
  rewrite ev.
  apply: (@giusti_10_3_weak_derivative_almost_agreement R m B hB hBM 1%N (d i)
    _ _ dV (reflect s (w_j j)) hDerV _ hEqV).
  apply: (measure_almost_everywhere_mono (hm B) _ (measure_almost_everywhere_true (hm B))).
  by move=> x _.
split=> //; split=> //; split; last by split.
pose b := (@euclidean_unit_ball_volume R m)*r^+m.
have hb0 : 0 <= b by rewrite /b mulr_ge0 ?exprn_ge0 ?ltW //; exact: (@euclidean_unit_ball_volumeE R m).2.
have hMass : (mu B) setT=b%:E.
  rewrite /measure_restrict setIT.
  have eB : B = metric_open_ball (0:E) r.
    apply/seteqP; split=> x; rewrite /metric_open_ball /= inner_metric_distanceE sub0r inner_normN; by [].
  by rewrite eB; exact: (@elliptic_open_ball_measure R m 0 r hr).
have hLoc f := @gt_7_22_lp_locally_integrable R m B p b f hp hb0 hMass.
apply: (@gt_7_4_weak_derivative_of_local_lone_limit R m B hB 1%N (d i) v z
  (fun j => reflect 1 (u_j j)) (fun j => reflect s (w_j j)) (hLoc _ hV) (hLoc _ hZ)).
- rewrite /v -ev.
  exact: (@gt_7_4_finite_lp_local_lone_limit R m B p b hp hb0 hMass _ _ hvE hvL).
- rewrite /z -ez.
  exact: (@gt_7_4_finite_lp_local_lone_limit R m B p b hp hb0 hMass _ _ hzE hzL).
exact: hApprox.
Qed.
End BoundaryReflectionLimit.
