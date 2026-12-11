(** Gilbarg and Trudinger (2001), the proof of Lemma 7.6, p. 152: the
    functions of class 1 with bounded derivative to which Lemma 7.5 is
    applied in order to approximate the positive part
    t^+ = max {t, 0}. Gilbarg and Trudinger use (t^2 + eps^2)^{1/2} - eps
    for t > 0; here f_m(t) = F((m+1) t)/(m+1), where F(s) = 0 for s <= 0,
    F(s) = s^2/2 for 0 <= s <= 1 and F(s) = s - 1/2 for s >= 1, whose
    derivative is Lipschitz. Also the affine functions t - c and -t,
    used in the proofs of Lemmas 7.6 and 7.7, p. 152. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology normedtype lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenDomainLaws NormHigherCurveDerivativeUP.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PositivePartFunctions.
Variable R : realType.
Local Notation NS := (fun s : R^o => `|s|).
Local Notation slope c := (@scalar_coefficient_linear_map R R^o c).

(** Source for [gt_7_6_slope_value]: the derivative f'(t) of a function
    on R acts by multiplication, Federer 3.1.11, p. 220. *)
Lemma gt_7_6_slope_value (c t : R) : slope c t = t * c.
Proof. by []. Qed.

(** Source for [gt_7_6_scalar_class_one]: a function f on R whose
    candidate derivative g satisfies the Taylor estimate
    |f(b) - f(a) - g(a)(b - a)| <= C (b - a)^2 and is Lipschitz is of
    class 1 with f' = g, Federer 3.1.1, p. 210; the functions of
    class 1 needed in the proofs of Lemmas 7.6 and 7.7, p. 152. *)
Lemma gt_7_6_scalar_class_one (f g : R -> R) (C : R) :
  0 <= C ->
  (forall a b, `|f b - f a - g a * (b - a)| <= C * (b - a) ^+ 2) ->
  (forall a b, `|g b - g a| <= C * `|b - a|) ->
  is_norm_class_one_field NS NS setT (f : R^o -> R^o)
    (fun a => slope (g a : R^o)).
Proof.
move=> hC hf hg.
have eh (a h : R) : a + h - a = h by rewrite (addrC a h) addrK.
have hrem a h : `|f (a + h) - f a - g a * h| <= C * `|h| * `|h|.
  have := hf a (a + h); rewrite eh.
  by rewrite -mulrA -normrM -expr2 [`|h ^+ 2|]ger0_norm ?sqr_ge0.
constructor.
- move=> a _; split; first exact: norm_full_domain_interior.
  move=> e he.
  have hK : 0 < C + `|g a| + 1 by have := normr_ge0 (g a); lra.
  exists (Num.min 1 (e / (C + `|g a| + 1))); split.
    by rewrite lt_min ltr01 divr_gt0.
  move=> h _; rewrite lt_min=> /andP[h1 h2].
  rewrite ltr_pdivlMr // in h2.
  have hr := hrem a h.
  have hh0 := normr_ge0 h; have hg0 := normr_ge0 (g a).
  have hCh : C * `|h| * `|h| <= C * `|h|.
    rewrite -[X in _ <= X]mulr1.
    by apply: ler_wpM2l; [exact: mulr_ge0 | exact: ltW].
  have eD : f (a + h) - f a = (f (a + h) - f a - g a * h) + g a * h.
    by rewrite subrK.
  change (`|f (a + h) - f a| < e).
  rewrite eD; apply: le_lt_trans (ler_normD _ _) _.
  rewrite normrM; lra.
- move=> a _; constructor.
  + exact: norm_full_domain_interior.
  + exists `|g a|; split; first exact: normr_ge0.
    by move=> t; rewrite gt_7_6_slope_value normrM mulrC.
  move=> e he.
  have hC1 : 0 < C + 1 by lra.
  exists (e / (C + 1)); split; first by rewrite divr_gt0.
  move=> h _ hh; rewrite ltr_pdivlMr // in hh.
  change (`|f (a + h) - f a - slope (g a) h| <= e * `|h|).
  rewrite gt_7_6_slope_value [h * _]mulrC.
  apply: le_trans (hrem a h) _.
  have hh0 := normr_ge0 h; nra.
move=> a _ e he.
have hC1 : 0 < C + 1 by lra.
exists (e / (C + 1)); split; first by rewrite divr_gt0.
move=> h _ hh v; rewrite ltr_pdivlMr // in hh.
change (`|v * g (a + h) - v * g a| <= e * `|v|).
rewrite -mulrBr normrM mulrC.
have hX : `|g (a + h) - g a| <= e.
  have := hg a (a + h); rewrite eh.
  have hh0 := normr_ge0 h; nra.
have hv0 := normr_ge0 v; nra.
Qed.

(** Source for [gt_7_6_ramp]: the derivative F' of the profile F, the
    analogue of t (t^2 + eps^2)^{-1/2} in the proof of Lemma 7.6,
    p. 152. *)
Definition gt_7_6_ramp (s : R) : R :=
  if s <= 0 then 0 else if s <= 1 then s else 1.

(** Source for [gt_7_6_ramp_primitive]: the profile F, the analogue of
    (t^2 + eps^2)^{1/2} - eps in the proof of Lemma 7.6, p. 152. *)
Definition gt_7_6_ramp_primitive (s : R) : R :=
  if s <= 0 then 0 else if s <= 1 then s ^+ 2 / 2 else s - 2^-1.

Local Notation F := gt_7_6_ramp_primitive.
Local Notation G := gt_7_6_ramp.

Local Lemma ramp_cases s :
  [\/ s <= 0 /\ F s = 0 /\ G s = 0,
    (0 < s /\ s <= 1) /\ F s = s ^+ 2 / 2 /\ G s = s |
    1 < s /\ F s = s - 2^-1 /\ G s = 1].
Proof.
rewrite /F /G /gt_7_6_ramp_primitive /gt_7_6_ramp.
case: (lerP s 0)=> h0; first by constructor 1.
by case: (lerP s 1)=> h1; [constructor 2 | constructor 3].
Qed.

(** Source for [gt_7_6_ramp_taylor]: the Taylor estimate for the
    profile F, whose derivative F' is 1-Lipschitz; proof of Lemma 7.6,
    p. 152. *)
Lemma gt_7_6_ramp_taylor x y :
  `|F y - F x - G x * (y - x)| <= (y - x) ^+ 2.
Proof.
have hsq := sqr_ge0 (y - x); rewrite ler_norml; apply/andP.
have [[hx [-> ->]]|[[hx0 hx1] [-> ->]]|[hx [-> ->]]] := ramp_cases x;
have [[hy [-> _]]|[[hy0 hy1] [-> _]]|[hy [-> _]]] := ramp_cases y;
split; nra.
Qed.

(** Source for [gt_7_6_ramp_lipschitz]: F' is 1-Lipschitz; proof of
    Lemma 7.6, p. 152. *)
Lemma gt_7_6_ramp_lipschitz x y : `|G y - G x| <= `|y - x|.
Proof.
have h1 := ler_norm (y - x).
have h2 : x - y <= `|y - x| by rewrite distrC; exact: ler_norm.
rewrite ler_norml; apply/andP.
have [[hx [_ ->]]|[[hx0 hx1] [_ ->]]|[hx [_ ->]]] := ramp_cases x;
have [[hy [_ ->]]|[[hy0 hy1] [_ ->]]|[hy [_ ->]]] := ramp_cases y;
split; lra.
Qed.

Local Lemma ramp_bounds s : 0 <= G s <= 1.
Proof.
by have [[_ [_ ->]]|[[h0 h1] [_ ->]]|[_ [_ ->]]] := ramp_cases s;
  apply/andP; split; lra.
Qed.

(** Source for [gt_7_6_positive_approximation]: the approximations
    f_m(t) = F((m+1) t)/(m+1) of t^+ in the proof of Lemma 7.6,
    p. 152. *)
Definition gt_7_6_positive_approximation (m : nat) (t : R) : R :=
  F (m.+1%:R * t) / m.+1%:R.

(** Source for [gt_7_6_positive_slope]: the derivatives
    f_m'(t) = F'((m+1) t) in the proof of Lemma 7.6, p. 152. *)
Definition gt_7_6_positive_slope (m : nat) (t : R) : R := G (m.+1%:R * t).

Local Notation fm := gt_7_6_positive_approximation.
Local Notation gm := gt_7_6_positive_slope.

(** Source for [gt_7_6_positive_approximation_class_one]: f_m is of
    class 1 with derivative f_m'; proof of Lemma 7.6, p. 152. *)
Lemma gt_7_6_positive_approximation_class_one m :
  is_norm_class_one_field NS NS setT (fm m : R^o -> R^o)
    (fun a => slope (gm m a : R^o)).
Proof.
have hl : 0 < m.+1%:R :> R by rewrite ltr0n.
have hl0 : m.+1%:R != 0 :> R by rewrite gt_eqF.
apply: (@gt_7_6_scalar_class_one _ _ m.+1%:R (ltW hl)).
  move=> a b; rewrite /fm /gm /gt_7_6_positive_approximation
    /gt_7_6_positive_slope.
  have h := gt_7_6_ramp_taylor (m.+1%:R * a) (m.+1%:R * b).
  have eX : (F (m.+1%:R * b) / m.+1%:R - F (m.+1%:R * a) / m.+1%:R -
      G (m.+1%:R * a) * (b - a)) * m.+1%:R =
      F (m.+1%:R * b) - F (m.+1%:R * a) -
      G (m.+1%:R * a) * (m.+1%:R * b - m.+1%:R * a).
    by rewrite !mulrBl !divfK //; ring.
  rewrite -eX normrM (gtr0_norm hl) in h.
  have e2 : (m.+1%:R * b - m.+1%:R * a) ^+ 2 =
      m.+1%:R * (b - a) ^+ 2 * m.+1%:R :> R by ring.
  by rewrite e2 ler_pM2r // in h.
move=> a b; rewrite /gm /gt_7_6_positive_slope.
have := gt_7_6_ramp_lipschitz (m.+1%:R * a) (m.+1%:R * b).
by rewrite -mulrBr normrM (gtr0_norm hl).
Qed.

(** Source for [gt_7_6_positive_slope_bound]: |f_m'| <= 1; proof of
    Lemma 7.6, p. 152. *)
Lemma gt_7_6_positive_slope_bound m t : `|gm m t| <= 1.
Proof.
have /andP[h0 h1] := ramp_bounds (m.+1%:R * t).
by rewrite /gm /gt_7_6_positive_slope ger0_norm.
Qed.

(** Source for [gt_7_6_positive_approximation_error]:
    |f_m(t) - t^+| <= 1/(m+1), the convergence f_m(u) -> u^+ in the proof
    of Lemma 7.6, p. 152. *)
Lemma gt_7_6_positive_approximation_error m t :
  `|fm m t - Num.max t 0| <= m.+1%:R^-1.
Proof.
have hl : 0 < m.+1%:R :> R by rewrite ltr0n.
have hl0 : m.+1%:R != 0 :> R by rewrite gt_eqF.
rewrite /fm /gt_7_6_positive_approximation.
case: (lerP t 0)=> ht.
  have hs : m.+1%:R * t <= 0 by rewrite pmulr_rle0.
  have [[_ [-> _]]|[[h0 _] _]|[h1 _]] := ramp_cases (m.+1%:R * t).
  - by rewrite mul0r subr0 normr0 invr_ge0 ltW.
  - by exfalso; lra.
  by exfalso; lra.
have e : F (m.+1%:R * t) / m.+1%:R - t =
    (F (m.+1%:R * t) - m.+1%:R * t) / m.+1%:R.
  by rewrite mulrBl [_ * t]mulrC mulfK.
have hi : 0 < m.+1%:R^-1 :> R by rewrite invr_gt0.
rewrite e normrM (gtr0_norm hi).
rewrite -[X in _ <= X]mul1r; apply: ler_wpM2r; first exact: ltW hi.
have hs : 0 < m.+1%:R * t by rewrite mulr_gt0.
rewrite ler_norml; apply/andP.
have [[hs0 _]|[[h0 h1] [-> _]]|[h1 [-> _]]] := ramp_cases (m.+1%:R * t);
  split; nra.
Qed.

(** Source for [gt_7_6_positive_slope_limit]: f_m'(t) is 0 for t <= 0
    and equals 1 for (m+1) t >= 1, so f_m'(u) -> chi_{u > 0}, as in the
    proof of Lemma 7.6, p. 152. *)
Lemma gt_7_6_positive_slope_limit t eps : 0 < eps ->
  exists N, forall m, (N <= m)%N ->
    `|gm m t - (if 0 < t then 1 else 0)| < eps.
Proof.
move=> he.
case: (ltrP 0 t)=> ht; last first.
  exists 0%N=> m _.
  have hs : m.+1%:R * t <= 0 by rewrite pmulr_rle0 ?ltr0n.
  rewrite /gm /gt_7_6_positive_slope.
  have [[_ [_ ->]]|[[h0 _] _]|[h1 _]] := ramp_cases (m.+1%:R * t).
  - by rewrite subrr normr0.
  - by exfalso; lra.
  by exfalso; lra.
have hq : 0 <= t^-1 by rewrite invr_ge0 ltW.
exists (Num.bound t^-1)=> m hm.
have hN := archi_boundP hq.
have hm1 : ((Num.bound t^-1)%:R <= m.+1%:R :> R).
  by rewrite ler_nat; apply: leq_trans hm _.
have hlt : t^-1 < m.+1%:R := lt_le_trans hN hm1.
have hs : 1 < m.+1%:R * t.
  by rewrite -ltr_pdivrMr // div1r.
rewrite /gm /gt_7_6_positive_slope.
have [[h0 _]|[[h0 h1] _]|[_ [_ ->]]] := ramp_cases (m.+1%:R * t).
- by exfalso; lra.
- by exfalso; lra.
by rewrite subrr normr0.
Qed.

(** Source for [gt_7_6_affine_class_one]: t -> c t + d is of class 1
    with derivative c; used for u - k (proof of Lemma 7.7) and for
    -u = (-1) u (proof of Lemma 7.6), p. 152. *)
Lemma gt_7_6_affine_class_one (c d : R) :
  is_norm_class_one_field NS NS setT ((fun t => c * t + d) : R^o -> R^o)
    (fun _ => slope (c : R^o)).
Proof.
apply: (@gt_7_6_scalar_class_one _ (fun _ => c) 0 (lexx 0)).
  move=> a b /=.
  have e : c * b + d - (c * a + d) - c * (b - a) = 0 by ring.
  by rewrite e normr0 mul0r.
by move=> a b; rewrite subrr normr0 mul0r.
Qed.

End PositivePartFunctions.
