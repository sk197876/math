(** Federer (1969), 4.3.18, p. 459. Good positive time levels
    tending to zero give a full tangent limit, as in 4.3.16,
    p. 456. A level in [1/(2s),1/s] gives a good scale in [s,2s]. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets set_interval reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  CurrentSpaces CurrentOrientedCone CurrentTangentRescaling CurrentTangentLocalFlat
  LocalFlatCurrentNeighbourhood CurrentTangentGoodScales
  LebesgueScalarMeasure MeasureUP MeasureBasic MeasureAlmostUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupTimeLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation Full := (@setT X).
Local Notation hFull := (fun x : X => fun _ : True => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Near := (@local_flat_current_near R h2 n m Full hFull).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation L := (@lebesgue_scalar_measure R).

(** Source for [analytic_blowup_time_inverse_positive]: the
    change from positive time to the dilation parameter in
    Federer 4.3.18, p. 459. *)
Lemma analytic_blowup_time_inverse_positive (r : R) : 0<r -> 0<r^-1.
Proof. by rewrite invr_gt0. Qed.

(** Source for [analytic_blowup_time_limit]: Federer 4.3.18,
    p. 459, after the mass of the shrinking positive slab
    has been bounded at almost every time level. *)
Theorem analytic_blowup_time_limit (b : X) (T Q : C) :
  @is_oriented_current_cone R h2 n m Q ->
  (forall (W : set XT), open W -> compact (closure W) ->
    forall δ, 0<δ -> exists a : R, 0<a /\
      measure_almost_everywhere L [set t : R | forall ht : 0<t, t<a ->
        Near W δ (Rescale b t^-1 (analytic_blowup_time_inverse_positive ht) T - Q)]) ->
  @is_current_local_flat_limit_at_infinity R h2 n m (fun r hr => Rescale b r hr T) Q.
Proof.
move=> hQ hGood.
apply: (@current_tangent_good_scales_limit R h2 n m b T Q hQ)=> W hW hC δ hd.
have [a [ha hA]] := hGood W hW hC δ hd.
exists (2/a); split; first by rewrite divr_gt0 ?ltr0n.
move=> s hs.
have hs0 : 0<s := lt_le_trans (divr_gt0 (@ltr0n R 2) ha) hs.
have h2s : 0<2*s by rewrite mulr_gt0 ?ltr0n.
have h12 : (1:R) < 2 by change ((1%:R:R) < 2%:R); rewrite ltr_nat.
have hLs : (2*s)^-1 < s^-1.
  rewrite ltf_pV2 ?hs0 ?h2s //.
  by rewrite -{1}(mul1r s) ltr_pM2r.
pose E : set R := (`[(2*s)^-1,s^-1])%classic.
have hEv : (0 < L E)%E.
  rewrite /E (@lebesgue_scalar_segment R _ _ (ltW hLs)).
  by rewrite lte_fin subr_gt0.
pose P := [set t : R | forall ht : 0<t, t<a ->
  Near W δ (Rescale b t^-1 (analytic_blowup_time_inverse_positive ht) T-Q)].
have hEP : exists t, E t /\ P t.
  apply: contrapT=> hNo.
  have hSub : E `<=` ~` P by move=> t ht htP; apply: hNo; exists t; split.
  have h := @measure_mono R R L (@lebesgue_scalar_is_measure R) _ _ hSub.
  change (L (~`P)=0%E) in hA.
  by rewrite hA in h; have := lt_le_trans hEv h; rewrite ltxx.
have [t [ht hT]] := hEP.
have /andP [hl hu] : (2*s)^-1 <= t <= s^-1 by move: ht; rewrite /E /= in_itv.
have ht0 : 0<t := lt_le_trans (analytic_blowup_time_inverse_positive h2s) hl.
have ha' : t<a.
  apply: le_lt_trans hu _.
  rewrite -(div1r s) ltr_pdivrMr //.
  have h := ler_wpM2l (ltW ha) hs.
  rewrite [a*(2/a)]mulrC divfK ?gt_eqF // in h.
  exact: lt_le_trans h12 h.
exists t^-1, (analytic_blowup_time_inverse_positive ht0); split; last exact: hT ht0 ha'.
apply/andP; split.
- rewrite -(div1r t) (ler_pdivlMr _ _ ht0) mulrC.
  by move: hu; rewrite -(div1r s) (ler_pdivlMr _ _ hs0).
- rewrite -(div1r t) (ler_pdivrMr _ _ ht0) mulrC.
  by move: hl; rewrite -(div1r (2*s)) (ler_pdivrMr _ _ h2s).
Qed.
End AnalyticBlowupTimeLimit.
