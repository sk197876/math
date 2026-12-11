(** Giusti (2003), section 3.4, Theorem 3.10, and the approximation
    in Theorem 3.9. Mollify on an interior neighbourhood of the
    support of a fixed cutoff. After multiplication, both the value
    and the full gradient converge in the ambient Lp space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerNorm InnerMetric InnerNormedTopology HilbertFormCompactness FiniteCoordinates Hom
  RealNormUP NormMetric NormDifferentialUP NormClassOneUP NormClassOneDirectionalField NormClassZeroTotalMeasurable
  MeasureUP MeasureRestriction MeasurableFunctionUP RestrictedFunctionMeasurability
  TotalScalarLpUP TotalScalarLpLattice TotalScalarLpClosure TotalScalarLpFiniteSeminorm TotalScalarCutoff
  FunctionLatticeSeminormUP ReciprocalSequenceLimits ExtendedRealOrderLimit.
From GT2001 Require Import MollificationGradientConvergence MollificationLpRestriction LocalMollification
  WeakDerivative SobolevTraceGradientApproximation SobolevGradientLength SobolevClassicalGradient.
From Giusti2003 Require Import BoundaryMollificationRestriction SobolevSmoothCutoffField
  SobolevClassicalGradientLength SobolevCutoffLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevCompactMollification.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation ST := (real_norm_metric_space GS).
Local Notation e := (@coordinate_basis R m).
Local Notation grad := (@gt_classical_gradient R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Variables (U A K : set E) (p d b : R) (eta : X -> R^o) (J : X -> H).
Local Notation V t := (@gt_7_3_interior_domain R m U t).
Local Notation C1 W f F := (is_norm_class_one_field NX NS W f F).
Local Notation L gamma f := (total_scalar_lp gamma p%:E f).
Local Notation N gamma f := (finite_total_scalar_lp_norm gamma p%:E f).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb U) (hAM : measure_measurable Leb A)
  (hK : compact K) (hKA : K `<=` A) (hA : A `<=` V d)
  (hd : 0 < d) (hp : 1 < p) (hm0 : (0 < m)%N)
  (hEta : C1 setT eta J) (hEtaB : forall x, `|eta x| <= 1)
  (hOff : forall x, ~ K x -> eta x=0 /\ J x=0)
  (hb : 0 <= b) (hJB : forall x, NX (grad J x) <= b).
Local Notation valcut f := (fun x : X => (eta x*f x : R^o)).
Local Notation gradcut f F := (fun x : X => eta x*:F x+f x*:grad J x).
Local Notation len F := (fun x : X => NX (F x)).
Local Notation err f g := (fun x : X => f x-g x).

Local Lemma giusti_3_10_supported_lp (v : X -> R) :
  (forall x, ~ A x -> v x=0) -> L (mu A) v -> L Leb v /\ N Leb v=N (mu A) v.
Proof.
move=> hV hv.
have h := @gt_7_2_zero_extension_lp_isometry R E Leb hLeb p (ltW hp) A hAM v hv.
have eV : @total_scalar_cutoff R E A v = v.
  apply: funext=> x; case: (pselect (A x))=> hx.
  - exact: (@total_scalar_cutoff_on R E A v x hx).
  by rewrite (@total_scalar_cutoff_off R E A v x hx) hV.
by rewrite eV in h.
Qed.

Local Lemma giusti_3_10_cutoff_on_restriction (f : X -> R) (F : X -> X) :
  L (mu A) f -> (forall i, L (mu A) (fun x => F x i)) -> L (mu A) (len F) ->
  (L Leb (valcut f) /\ N Leb (valcut f) <= N (mu A) f) /\
  (L Leb (len (gradcut f F)) /\ N Leb (len (gradcut f F)) <= N (mu A) (len F)+b*N (mu A) f).
Proof.
move=> hf hF hL.
have hMeas (g : X -> R^o) : norm_class_zero NX NS setT g ->
    is_measure_measurable_function (mu A) (total_scalar_function g).
  move=> hg.
  exact: (@measurable_function_for_restricted_measure R E ST Leb hLeb A _
  (@norm_class_zero_total_measurable R X R^o NX NS GX GS Leb hLeb
    (@euclidean_distribution_measure_open R m) g hg)).
have hEtaM := hMeas eta (norm_class_one_zero hEta).
have hJM i : is_measure_measurable_function (mu A) (total_scalar_function (fun x => grad J x i)).
  have eJ : (fun x : X => grad J x i) = (fun x => J x (e i)).
    by apply: funext=> x; rewrite /gt_classical_gradient ffunE.
  rewrite eJ; apply: hMeas.
  exact: (@norm_class_one_directional_continuous R X R^o NX NS GX GS setT eta J (e i) hEta).
have [hV hVB] := @giusti_3_10_bounded_multiplier R E (mu A) (hm A) p eta f 1
  ler01 hEtaM hEtaB hf.
have [hG hGB] := @giusti_3_10_cutoff_gradient_lp R E (mu A) (hm A) p m eta (grad J) b
  hEtaM hEtaB hJM hb hJB f F (ltW hp) hf hF hL.
have hKO x (hx : ~ A x) : ~ K x by move=> hxK; exact: hx (@hKA x hxK).
have hVO x (hx : ~ A x) : valcut f x=0 by rewrite (@hOff x (hKO x hx)).1 mul0r.
have hGO x (hx : ~ A x) : len (gradcut f F) x=0.
  have [he hJ] := @hOff x (hKO x hx).
  have eJ : grad J x = 0 by apply/ffunP=> i; rewrite /gt_classical_gradient !ffunE hJ hom_zeroE.
  by rewrite he eJ scale0r scaler0 addr0 inner_norm0.
have [hVL eV] := @giusti_3_10_supported_lp _ hVO hV.
have [hGL eG] := @giusti_3_10_supported_lp _ hGO hG.
split; split=> //.
- by rewrite eV; move: hVB; rewrite mul1r.
by rewrite eG.
Qed.

Theorem giusti_3_10_compact_gradient_approximation (f : X -> R) (w : 'I_m -> X -> R) :
  L (mu U) f ->
  (forall i, L (mu U) (w i) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i) f (w i)) ->
  let W := (fun x : X => ([ffun i => w i x] : X)) in
  L Leb (valcut f) /\ L Leb (len (gradcut f W)) /\
  N Leb (len (gradcut f W)) <= N (mu U) (len W)+b*N (mu U) f /\
  forall eps, 0 < eps -> exists (v : X -> R^o) (D : X -> H),
    C1 setT v D /\ (forall x, ~ K x -> v x=0) /\
    L Leb v /\
    L Leb (err v (valcut f)) /\ N Leb (err v (valcut f)) < eps /\
    L Leb (len (err (grad D) (gradcut f W))) /\ N Leb (len (err (grad D) (gradcut f W))) < eps.
Proof.
move=> hf hw W.
have hAU x (hx : A x) : U x.
  have [t [ht hT]] := @hA x hx.
  apply: hT; by rewrite subrr inner_norm0; exact: ltW (lt_trans hd ht).
have hRestrict g : L (mu U) g -> L (mu A) g /\ N (mu A) g <= N (mu U) g.
  move=> hg.
  have [hG eN] := @gt_7_2_zero_extension_lp_isometry R E Leb hLeb p (ltW hp) U hUM g hg.
  have h := @giusti_3_6_mollification_restriction_bound R E Leb hLeb p (ltW hp) A hAM
    (@total_scalar_cutoff R E U g) g hG (fun x hx => @total_scalar_cutoff_on R E U g x (hAU x hx)).
  by rewrite eN in h.
have hWi i : L (mu U) (fun x => W x i).
  have eW : (fun x : X => W x i)=w i by apply: funext=> x; rewrite /W ffunE.
  by rewrite eW; exact: (hw i).1.
have hW := @gt_sobolev_gradient_length_lp R E m (mu U) (hm U) p (ltW hp) W hWi.
have [hFA hFAb] := @hRestrict f hf.
have [hWA hWAb] := @hRestrict (len W) hW.
have [[hV _] [hG hGb]] := @giusti_3_10_cutoff_on_restriction f W
  hFA (fun i => (@hRestrict (fun x => W x i) (hWi i)).1) hWA.
split=> //; split=> //; split.
- exact: le_trans hGb (lerD hWAb (@ler_wpM2l R b hb _ _ hFAb)).
move=> eps he.
have [g [P [hSmooth hNear]]] := @gt_7_6_mollification_gradient_converges R m U hU hUM A p d hAM hd hA f w hm0 hp hf hw.
pose e0 := eps/(1+b).
have hb0 : 1 <= 1+b.
  have h := lerD (lexx (1:R)) hb.
  by rewrite addr0 in h.
have hb1 : 0 < 1+b := lt_le_trans ltr01 hb0.
have he0 : 0 < e0 by rewrite /e0 divr_gt0.
have [delta [hDelta hN]] := hNear e0 he0.
pose t := Num.min delta d / 2.
have hd0 : 0 < Num.min delta d by rewrite lt_min hDelta hd.
have ht : 0 < t by rewrite /t divr_gt0 ?ltr0n.
have htB : t < Num.min delta d.
  rewrite /t ltr_pdivrMr ?ltr0n // -{1}[Num.min delta d]mulr1.
  by rewrite (ltr_pM2l hd0); change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
have htD : t < d by apply: lt_le_trans htB _; rewrite ge_min lexx orbT.
have htDel : t < delta by apply: lt_le_trans htB _; rewrite ge_min lexx.
have hAV x (hx : A x) : V t x.
  have [s [hs hS]] := @hA x hx.
  by exists s; split=> //; exact: lt_trans htD hs.
have hKV x (hx : K x) : V t x := @hAV x (@hKA x hx).
have hVt x (hx : V t x) : norm_domain_interior NX (V t) x :=
  (@norm_class_one_zero R X R^o NX NS (V t) (g t) (P t) (hSmooth t ht) x hx).1.
have [hVC hVO] := @giusti_3_10_cutoff_class_one R m (V t) K hVt hK hKV eta (g t) J (P t)
  hEta (hSmooth t ht) hOff.
pose v := valcut (g t).
pose D x := eta x*:P t x+g t x*:J x.
have [hDf [hDG hCD]] := hN t ht htDel.
have hErrGrad i : L (mu A) (fun x => err (grad (P t)) W x i).
  have e : (fun x : X => err (grad (P t)) W x i)=(fun x => grad (P t) x i-w i x).
    by apply: funext=> x; rewrite /W !ffunE.
  by rewrite e; exact: hCD i.
have [[hVE hVB] [hGE hGB]] := @giusti_3_10_cutoff_on_restriction
  (err (g t) f) (err (grad (P t)) W) hDf.1 hErrGrad hDG.1.
have eV : valcut (err (g t) f)=err v (valcut f) by apply: funext=> x; rewrite /v mulrBr.
have eG : len (gradcut (err (g t) f) (err (grad (P t)) W)) = len (err (grad D) (gradcut f W)).
  apply: funext=> x; congr (NX _).
  by rewrite /D giusti_3_9_classical_gradient_cutoff !scalerBr !scalerBl opprD addrACA.
rewrite eV in hVE hVB; rewrite eG in hGE hGB.
have hv : L Leb v.
  have h := @total_scalar_lp_add R E Leb hLeb p%:E _ _ hVE hV.
  have eSum : (fun x => err v (valcut f) x+valcut f x)=v
    by apply: funext=> x; rewrite subrK.
  by rewrite eSum in h.
exists v,D; split=> //; split; first by move=> x hx; exact: (@hVO x hx).1.
split=> //; split=> //; split.
- apply: lt_le_trans (le_lt_trans hVB hDf.2) _.
  by rewrite /e0 (@ler_pdivrMr R _ _ _ hb1) -{1}[eps]mulr1 (ler_pM2l he).
split=> //.
apply: le_lt_trans hGB _.
have eE : e0+b*e0=eps.
  rewrite -{1}[e0]mul1r -mulrDl mulrC /e0 divfK //.
  by rewrite gt_eqF.
rewrite -eE.
exact: ltr_leD hDG.2 (@ler_wpM2l R b hb _ _ (ltW hDf.2)).
Qed.

Theorem giusti_3_10_compact_gradient_sequence (f : X -> R) (w : 'I_m -> X -> R) :
  L (mu U) f ->
  (forall i, L (mu U) (w i) /\ has_weak_derivative hU (gt_one_coordinate_multiindex i) f (w i)) ->
  let W := (fun x : X => ([ffun i => w i x] : X)) in
  L Leb (valcut f) /\ L Leb (len (gradcut f W)) /\
  N Leb (len (gradcut f W)) <= N (mu U) (len W)+b*N (mu U) f /\
  exists (v : nat -> X -> R^o) (D : nat -> X -> H),
    (forall j, C1 setT (v j) (D j) /\ (forall x, ~ K x -> v j x=0)) /\
    (forall j, L Leb (v j) /\ L Leb (len (err (grad (D j)) (gradcut f W)))) /\
    extended_order_limit (fun j => (N Leb (err (v j) (valcut f)))%:E) 0 /\
    extended_order_limit (fun j => (N Leb (len (err (grad (D j)) (gradcut f W))))%:E) 0.
Proof.
move=> hf hw W.
have [hV [hG [hB hApprox]]] := @giusti_3_10_compact_gradient_approximation f w hf hw.
split=> //; split=> //; split=> //.
pose eps j := ((j.+1%:R : R)^-1).
have he j : 0 < eps j by rewrite /eps invr_gt0 ltr0n.
have hChoice j : exists q : (X -> R^o)*(X -> H),
    C1 setT q.1 q.2 /\ (forall x, ~ K x -> q.1 x=0) /\ L Leb q.1 /\
    L Leb (err q.1 (valcut f)) /\ N Leb (err q.1 (valcut f)) < eps j /\
    L Leb (len (err (grad q.2) (gradcut f W))) /\
    N Leb (len (err (grad q.2) (gradcut f W))) < eps j.
  have [v [D h]] := hApprox (eps j) (he j).
  by exists (v,D).
have [q hq] := choice hChoice.
exists (fun j => (q j).1),(fun j => (q j).2).
split; first by move=> j; exact: (conj (hq j).1 (hq j).2.1).
split; first by move=> j; exact: (conj (hq j).2.2.1 (hq j).2.2.2.2.2.1).
have hN g : L Leb g -> 0 <= N Leb g :=
  @function_seminorm_nonnegative R E _ _ (@finite_total_scalar_lp_norm_laws R E Leb hLeb p%:E) g.
split; apply: (@reciprocal_natural_error_limit R)=> j.
- rewrite (ger0_norm (hN _ (hq j).2.2.2.1)).
  exact: ltW (hq j).2.2.2.2.1.
rewrite (ger0_norm (hN _ (hq j).2.2.2.2.2.1)).
exact: ltW (hq j).2.2.2.2.2.2.
Qed.
End SobolevCompactMollification.
