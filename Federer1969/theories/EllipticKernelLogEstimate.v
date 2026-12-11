(** Federer (1969), 5.2.11, p. 548: elementary estimates for the
    difference quotients of the functions G and G' of p. 548, used to
    differentiate H_v twice under the integral sign. With the weight
      L(s) = 1 + |log|s||
    we prove: if f is differentiable at every s <> 0 with derivative
    f'(s), and for |s| <= rho
      |f'(s)| <= C L(s),     |f(s) - f(0)| <= C |s| L(s),
    then for a <> 0, |b| <= 1, t <> 0 with |a| + |t| <= rho
      |t^(-1) (f(a + t b) - f(a)) - b f'(a)| <= K L(a),
    where K depends only on C and rho. The proof distinguishes
    2|t| <= |a| (mean value inequality, 3.1.1, p. 211, on a segment
    avoiding 0) and |a| < 2|t| (the bound on f(s) - f(0) and the
    monotonicity of s L(s)). Both G (with f' = G') and G' (with
    f' = G'') satisfy the hypotheses, for m odd and for m even. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  reals lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP
  NormDifferentialScalar RealCurveDerivativeUP NormedCurveDerivativeUP
  NormedCurveChainRule NormedAffineCurve NormPartialDerivativeSegment
  RealExponentialUP RealExponentialSealed RealExponentialLaws
  EllipticKernelProfile.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LogEstimate.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).
Local Notation abs := (fun t : R^o => `|t|).

(** Source for [log_weight]: the weight 1 + |log|s|| dominating G''
    near 0 for m even, Federer 5.2.11, p. 548. *)
Definition log_weight (s : R) : R := 1 + `|log `|s| |.

Lemma log_weight_ge1 (s : R) : 1 <= log_weight s.
Proof. by rewrite /log_weight lerDl normr_ge0. Qed.

Lemma log_weight_abs (s : R) : log_weight `|s| = log_weight s.
Proof. by rewrite /log_weight normr_id. Qed.

(** Source for [log_abs_between]: monotonicity of log, Federer
    2.4.13, p. 88: |log s| <= |log p| + |log q| for 0 < p <= s <= q. *)
Lemma log_abs_between (p s q : R) : 0 < p -> p <= s -> s <= q ->
  `|log s| <= `|log p| + `|log q|.
Proof.
move=> hp hps hsq.
have hs : 0 < s by exact: lt_le_trans hps.
have hq : 0 < q by exact: lt_le_trans hsq.
have hlq : log s <= log q by rewrite real_logarithm_order.
have hlp : log p <= log s by rewrite real_logarithm_order.
have h1 := ler_norm (log q); have h2 := ler_norm (- log p).
rewrite normrN in h2.
have h3 := normr_ge0 (log p); have h4 := normr_ge0 (log q).
case: (lerP 0 (log s))=> h.
  by rewrite ger0_norm //; lra.
by rewrite ltr0_norm //; lra.
Qed.

(** Source for [log_two_bound]: 0 <= log 2 <= 1, from log x <= x - 1,
    Federer 2.4.13, p. 88. *)
Lemma log_two_bound : 0 <= log 2 /\ log 2 <= 1.
Proof.
split; last first.
  have := real_logarithm_tangent (R := R) (x := 2) (ltr0Sn _ 1); lra.
rewrite -(real_logarithm_one R) real_logarithm_order //; lra.
Qed.

(** Source for [log_half_bound]: |log(s/2)| <= |log s| + 1 for
    s > 0. *)
Lemma log_half_bound (s : R) : 0 < s -> `|log (s / 2)| <= `|log s| + 1.
Proof.
move=> hs; rewrite real_logarithm_ratio //.
have [h0 h1] := log_two_bound.
apply: (le_trans (ler_normB _ _)).
by rewrite (ger0_norm h0) lerD2l.
Qed.

(** Source for [log_weight_monotone]: s |-> s (1 + |log s|) is
    nondecreasing on [0, oo), from log(t/s) <= t/s - 1, Federer
    2.4.13, p. 88. *)
Lemma log_weight_monotone (s t : R) : 0 <= s -> s <= t ->
  s * log_weight s <= t * log_weight t.
Proof.
move=> hs hst.
have ht : 0 <= t by exact: le_trans hst.
have hLt := log_weight_ge1 t.
case: (eqVneq s 0)=> [->|hs0].
  by rewrite mul0r mulr_ge0 // (le_trans ler01).
have hs' : 0 < s by rewrite lt_def hs0.
have ht' : 0 < t by exact: lt_le_trans hst.
rewrite /log_weight (ger0_norm hs) (ger0_norm ht).
have hT := real_logarithm_tangent (R := R) (x := t / s) (divr_gt0 ht' hs').
rewrite real_logarithm_ratio // in hT.
have hT' : s * (log t - log s) <= t - s.
  have := ler_wpM2l (ltW hs') hT.
  by rewrite mulrBr mulrBr mulr1 mulrCA mulfV ?mulr1 // gt_eqF.
have hab : log s <= log t by rewrite real_logarithm_order.
case: (lerP 0 (log s))=> ha.
  rewrite (ger0_norm ha) (ger0_norm (le_trans ha hab)).
  by apply: ler_pM; lra.
rewrite (ltr0_norm ha).
case: (lerP 0 (log t))=> hb.
  rewrite (ger0_norm hb); nra.
rewrite (ltr0_norm hb); nra.
Qed.

(** Source for [profile_segment_increment]: the mean value
    inequality, Federer 3.1.1, p. 211, for a real function along the
    segment from a to a + h. *)
Lemma profile_segment_increment (f f' : R -> R) (a h C : R) :
  0 <= C ->
  (forall tau, 0 <= tau -> tau <= 1 ->
    @has_normed_curve_derivative R R^o abs f (a + tau * h)
      (f' (a + tau * h)) /\ `|f' (a + tau * h)| <= C) ->
  `|f (a + h) - f a| <= C * `|h|.
Proof.
move=> hC hf.
have hb := @normed_curve_derivative_segment_bound R R^o abs
  (@scalar_absolute_value_norm R) (fun tau => (f (a + tau * h) : R^o))
  (C * `|h|) (mulr_ge0 hC (normr_ge0 h)).
rewrite mul1r mul0r addr0 in hb; apply: hb=> tau h0 h1.
have [hd hB] := hf tau h0 h1.
exists (h *: (f' (a + tau * h) : R^o)); split.
  have hs : has_real_curve_derivative (fun tau => a + tau * h) tau h.
    apply/scalar_normed_curve_derivative.
    exact: (@affine_normed_curve_derivative R R^o abs
      (@scalar_absolute_value_norm R) a h tau).
  exact: (normed_curve_derivative_compose
    (@scalar_absolute_value_norm R) hs hd).
change (`|h * f' (a + tau * h)| <= C * `|h|).
by rewrite normrM mulrC ler_wpM2r.
Qed.

Variables (f f' : R -> R) (C rho : R).
Hypothesis hC : 0 <= C.
Hypothesis hf : forall s, s != 0 ->
  @has_normed_curve_derivative R R^o abs f s (f' s).
Hypothesis hbound : forall s, `|s| <= rho ->
  `|f' s| <= C * log_weight s /\ `|f s - f 0| <= C * (`|s| * log_weight s).

(** Source for [profile_quotient_constant]: the constant K of the
    difference-quotient estimate. *)
Definition profile_quotient_constant : R :=
  C * (3 + `|log rho| + 6 * (1 + `|log (3 * rho)|)).

(** Source for [profile_quotient_bound]: Federer 5.2.11, p. 548, the
    domination of the difference quotients of G and G' needed to
    differentiate under the integral sign (2.4.9, p. 85). *)
Lemma profile_quotient_bound (a b t : R) :
  a != 0 -> `|b| <= 1 -> t != 0 -> `|a| + `|t| <= rho ->
  `|t^-1 * (f (a + t * b) - f a) - b * f' a| <=
    profile_quotient_constant * log_weight a.
Proof.
move=> ha hb ht hat.
have ha' : 0 < `|a| by rewrite normr_gt0.
have ht' : 0 < `|t| by rewrite normr_gt0.
have hLa := log_weight_ge1 a.
have hla := normr_ge0 (log `|a|).
have hlr := normr_ge0 (log rho).
have hl3 := normr_ge0 (log (3 * rho)).
have hA : `|a| <= rho by have := normr_ge0 t; lra.
have [hfa _] := hbound hA.
have hfa' : `|b * f' a| <= C * log_weight a.
  rewrite normrM; apply: (le_trans (ler_wpM2r (normr_ge0 _) hb)).
  by rewrite mul1r.
have htb : `|t * b| <= `|t|.
  by rewrite normrM -{2}[`|t|]mulr1 ler_wpM2l.
suff hD : `|t^-1 * (f (a + t * b) - f a)| <=
    C * (2 + `|log rho| + 6 * (1 + `|log (3 * rho)|)) * log_weight a.
  apply: (le_trans (ler_normB _ _)).
  rewrite /profile_quotient_constant.
  have hE : C * (3 + `|log rho| + 6 * (1 + `|log (3 * rho)|)) *
      log_weight a =
    C * (2 + `|log rho| + 6 * (1 + `|log (3 * rho)|)) * log_weight a +
    C * log_weight a by ring.
  by rewrite hE lerD.
rewrite normrM normrV ?unitfE //.
rewrite -(ler_pM2l ht') mulrA mulfV ?gt_eqF // mul1r.
case: (lerP (2 * `|t|) `|a|)=> hcase.
  (* the segment from a to a + t b avoids 0 *)
  pose K1 := C * ((2 + `|log rho|) * log_weight a).
  have hK1 : 0 <= K1.
    by rewrite /K1 mulr_ge0 // mulr_ge0 //; lra.
  have hI := @profile_segment_increment f f' a (t * b) K1 hK1.
  have hseg : `|f (a + t * b) - f a| <= K1 * `|t * b|.
    apply: hI=> tau h0 h1.
    have hxi1 : `|a| / 2 <= `|a + tau * (t * b)|.
      have hn : `|tau * (t * b)| <= `|t|.
        rewrite normrM ger0_norm //; apply: (le_trans _ htb).
        by rewrite -{2}[`|t * b|]mul1r ler_wpM2r.
      have := ler_normD (a + tau * (t * b)) (- (tau * (t * b))).
      rewrite addrK normrN; lra.
    have hxi0 : 0 < `|a + tau * (t * b)|.
      by apply: lt_le_trans hxi1; rewrite divr_gt0.
    have hxi2 : `|a + tau * (t * b)| <= rho.
      apply: le_trans (ler_normD _ _) _.
      rewrite normrM ger0_norm //; apply: le_trans hat.
      rewrite lerD2l; apply: le_trans htb.
      by rewrite -{2}[`|t * b|]mul1r ler_wpM2r.
    split.
      apply: hf; by rewrite -normr_gt0.
    have [hb1 _] := hbound hxi2.
    apply: (le_trans hb1); rewrite /K1 ler_wpM2l //.
    rewrite /log_weight.
    have hbet := log_abs_between (divr_gt0 ha' (ltr0Sn _ 1)) hxi1 hxi2.
    have hh := log_half_bound ha'.
    rewrite /log_weight in hLa.
    nra.
  apply: (le_trans hseg); rewrite /K1.
  have hle : K1 * `|t * b| <= K1 * `|t| by rewrite ler_wpM2l.
  apply: (le_trans hle); rewrite /K1.
  have hX : (2 + `|log rho|) * log_weight a <=
      (2 + `|log rho| + 6 * (1 + `|log (3 * rho)|)) * log_weight a.
    by rewrite ler_wpM2r ?(le_trans ler01 hLa) //; lra.
  have hCt : 0 <= C * `|t| by rewrite mulr_ge0.
  nra.
(* the segment from a to a + t b may meet 0 *)
have h3t : 0 < 3 * `|t| by rewrite mulr_gt0.
have hs1 : `|a + t * b| <= 3 * `|t|.
  by apply: (le_trans (ler_normD _ _)); lra.
have hs1r : `|a + t * b| <= rho.
  apply: (le_trans (ler_normD _ _)); lra.
have hs2 : `|a| <= 3 * `|t| by lra.
have [_ hf1] := hbound hs1r.
have [_ hf2] := hbound hA.
have hM1 := log_weight_monotone (normr_ge0 _) hs1.
have hM2 := log_weight_monotone (normr_ge0 _) hs2.
rewrite !log_weight_abs in hM1 hM2.
have hW : log_weight (3 * `|t|) <= (1 + `|log (3 * rho)|) * log_weight a.
  have h3r : 3 * `|t| <= 3 * rho by have := normr_ge0 a; lra.
  have hbet := log_abs_between ha' hs2 h3r.
  rewrite /log_weight (ger0_norm (ltW h3t)).
  have hcy : 0 <= `|log (3 * rho)| * `|log `|a| | by rewrite mulr_ge0.
  lra.
have hsplit : `|f (a + t * b) - f a| <=
    `|f (a + t * b) - f 0| + `|f a - f 0|.
  have -> : f (a + t * b) - f a = (f (a + t * b) - f 0) - (f a - f 0)
    by ring.
  exact: ler_normB.
apply: (le_trans hsplit).
have hLW := log_weight_ge1 (3 * `|t|).
have hC1 : C * (`|a + t * b| * log_weight (a + t * b)) <=
    C * (3 * `|t| * log_weight (3 * `|t|)) by rewrite ler_wpM2l.
have hC2 : C * (`|a| * log_weight a) <=
    C * (3 * `|t| * log_weight (3 * `|t|)) by rewrite ler_wpM2l.
have hfin : 2 * (C * (3 * `|t| * log_weight (3 * `|t|))) <=
    `|t| * (C * (2 + `|log rho| + 6 * (1 + `|log (3 * rho)|)) *
      log_weight a).
  have hCW := ler_wpM2l (normr_ge0 t) (ler_wpM2l hC hW).
  have h2 : 0 <= `|t| * (C * ((2 + `|log rho|) * log_weight a)).
    by rewrite !mulr_ge0 //; lra.
  lra.
lra.
Qed.
End LogEstimate.

Section ProfileEstimate.
Variable R : realType.
Local Notation log := (@RealExponential.logarithm R).
Local Notation abs := (fun t : R^o => `|t|).

(** Source for [elliptic_profile_curve_derivative]: Federer 5.2.11,
    p. 548: G_(j+1) is the derivative of G_j at s <> 0 (j < 2). *)
Lemma elliptic_profile_curve_derivative (odd : bool) (j : nat) (s : R) :
  (j < 2)%N -> s != 0 ->
  @has_normed_curve_derivative R R^o abs (elliptic_kernel_profile odd j) s
    (elliptic_kernel_profile odd j.+1 s).
Proof.
move=> hj hs; have [L [hL hLv]] := kernel_profile_derivative odd hj hs.
have [_ hd] := (norm_differential_real_source
  (@scalar_absolute_value_norm R) _ _ _ _).1 hL.
by rewrite hLv scale1r in hd.
Qed.

(** Source for [elliptic_profile_zero]: G(0) = G'(0) = 0, Federer
    5.2.11, p. 548. *)
Lemma elliptic_profile_zero (odd : bool) (j : nat) : (j < 2)%N ->
  elliptic_kernel_profile odd j (0 : R) = 0.
Proof.
by case: odd; case: j=> [|[|//]] _ /=; rewrite ?normr0 ?expr0n /=;
  rewrite ?mul0r ?mulr0 ?addr0.
Qed.

(** Source for [elliptic_profile_log_bounds]: for |s| <= rho,
      |G_(j+1)(s)| <= C L(s),  |G_j(s) - G_j(0)| <= C |s| L(s)
    with C = 1 + rho + rho^2 and j < 2, Federer 5.2.11, p. 548. *)
Lemma elliptic_profile_log_bounds (odd : bool) (j : nat) (rho : R) :
  (j < 2)%N -> 0 <= rho -> forall s, `|s| <= rho ->
  `|elliptic_kernel_profile odd j.+1 s| <=
    (1 + rho + rho ^+ 2) * log_weight s /\
  `|elliptic_kernel_profile odd j s - elliptic_kernel_profile odd j 0| <=
    (1 + rho + rho ^+ 2) * (`|s| * log_weight s).
Proof.
move=> hj hr s hs; rewrite elliptic_profile_zero // subr0 /log_weight expr2.
set l := `|log `|s| |.
have hl : 0 <= l by exact: normr_ge0.
have hs0 := normr_ge0 s.
pose W := (1 + rho + rho * rho) * (1 + l).
have hrr : 0 <= rho * rho by exact: mulr_ge0.
have hW1 : 1 + l <= W by rewrite /W ler_peMl; lra.
have hWr : rho * (1 + l) <= W by rewrite /W ler_wpM2r; lra.
have hWrr : rho * rho <= W.
  apply: le_trans (_ : rho * rho * 1 <= W); first by rewrite mulr1.
  rewrite /W; apply: ler_pM; lra.
have hWr' : rho <= W.
  apply: le_trans hWr; rewrite ler_peMr //; lra.
have hsW1 := ler_wpM2l hs0 hW1.
have hsWr := ler_wpM2l hs0 hWr.
have hsWrr := ler_wpM2l hs0 hWrr.
have hss : `|s| * `|s| <= rho * rho by apply: ler_pM.
have hsss := ler_wpM2l hs0 hss.
have hss0 : 0 <= `|s| * `|s| by exact: mulr_ge0.
have hsss0 : 0 <= `|s| * (`|s| * `|s|) by exact: mulr_ge0.
have hl1 : 0 <= 1 + l by lra.
have hssl := ler_wpM2r hl1 (ler_wpM2l hs0 hs).
rewrite -!mulrA in hssl.
have hsl1 := ler_wpM2r hl1 hs.
have h2r : `|2^-1 : R| = 2^-1 by rewrite ger0_norm // invr_ge0 ler0n.
have h6r : `|6^-1 : R| = 6^-1 by rewrite ger0_norm // invr_ge0 ler0n.
have h34r : `|3 / 4 : R| = 3 / 4 by rewrite ger0_norm //; lra.
have hsl : `|s * log `|s| + - 1 * s| <= `|s| * (1 + l).
  apply: (le_trans (ler_normD _ _)).
  by rewrite normrM mulN1r normrN mulrDr mulr1 addrC.
rewrite [_ * (`|s| * _)]mulrCA -/W.
case: odd; case: j hj=> [|[|//]] _ /=.
- have e1 : `|2^-1 * (s * `|s|)| = 2^-1 * (`|s| * `|s|).
    by rewrite !normrM normr_id h2r.
  have e2 : `|6^-1 * `|s| ^+ 3| = 6^-1 * (`|s| * (`|s| * `|s|)).
    by rewrite normrM normrX normr_id h6r !exprS expr0 mulr1.
  rewrite e1 e2 -/W; split; lra.
- have e1 : `|2^-1 * (s * `|s|)| = 2^-1 * (`|s| * `|s|).
    by rewrite !normrM normr_id h2r.
  rewrite normr_id e1 -/W; split; [lra|].
  have : `|s| * `|s| <= `|s| * rho by rewrite ler_wpM2l.
  have : `|s| * rho <= `|s| * W by rewrite ler_wpM2l.
  lra.
- have h2 : `|2^-1 * (s ^+ 2 * log `|s|) + - (3 / 4) * s ^+ 2| <=
      `|s| * (`|s| * (1 + l)).
    apply: (le_trans (ler_normD _ _)).
    rewrite !normrM normrN h2r h34r -/l.
    have -> : `|s| * (`|s| * (1 + l)) = `|s| * `|s| + `|s| * `|s| * l
      by ring.
    have : 0 <= `|s| * `|s| * l by rewrite !mulr_ge0.
    lra.
  rewrite -/W; split; lra.
- by rewrite -/W -/l; split; lra.
Qed.

(** Source for [elliptic_profile_quotient_bound]: Federer 5.2.11,
    p. 548: for j < 2, a <> 0, |b| <= 1, t <> 0, |a| + |t| <= rho,
      |t^(-1) (G_j(a + t b) - G_j(a)) - b G_(j+1)(a)| <= K L(a). *)
Lemma elliptic_profile_quotient_bound (odd : bool) (j : nat) (rho : R) :
  (j < 2)%N -> 0 < rho -> exists K : R, 0 <= K /\
  forall a b t, a != 0 -> `|b| <= 1 -> t != 0 -> `|a| + `|t| <= rho ->
  `|t^-1 * (elliptic_kernel_profile odd j (a + t * b) -
      elliptic_kernel_profile odd j a) -
    b * elliptic_kernel_profile odd j.+1 a| <= K * log_weight a.
Proof.
move=> hj hr.
have hC : 0 <= 1 + rho + rho ^+ 2 by rewrite addr_ge0 ?sqr_ge0 //; lra.
exists (profile_quotient_constant (1 + rho + rho ^+ 2) rho); split.
  rewrite /profile_quotient_constant mulr_ge0 //.
  by rewrite addr_ge0 ?mulr_ge0 ?addr_ge0 ?normr_ge0 //; lra.
have hd s : s != 0 -> @has_normed_curve_derivative R R^o abs
    (elliptic_kernel_profile odd j) s (elliptic_kernel_profile odd j.+1 s).
  by move=> hs; exact: elliptic_profile_curve_derivative.
have hB := elliptic_profile_log_bounds odd hj (ltW hr).
exact: (profile_quotient_bound hC hd hB).
Qed.
End ProfileEstimate.
