(** Allard (1972), 4.10(1), pp. 441–442; blueprint al:4.10(1). Smooth
    one-dimensional profiles for the proof of 4.10(1). For r ∈ R and
    0 < h let γ_h(s) = 0 for s ≤ r, γ_h(s) = (s − r)/h for r < s < r + h
    and γ_h(s) = 1 for s ≥ r + h. The proof approximates γ_h by smooth
    functions φ with φ(s) = 0 for s ≤ r and φ(s) = 1 for s ≥ r + h,
    with |φ| ≤ 1 and |φ'| ≤ C/h for a constant C independent of φ. At each
    point s the approximations of the sequence constructed here eventually
    equal γ_h(s), and their derivatives eventually equal h^{-1} on
    (r, r + h) and zero elsewhere; at r and at r + h the approximations are
    taken from the side prescribed in the blueprint.

    The construction uses the plateau bump of [allard_radial_scalar_cutoff]
    to obtain a smooth step β with β = 0 on (−∞, 0] and β = 1 on [1, ∞).
    With e = h/(j + 2) the j-th profile is (1 − c) u + c, where
    u(s) = β((s − r)/e) (s − r)/h and c(s) = β((s − r − h)/e + 1). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals topology normedtype lra ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormRegularity
  NormRegularityOperations NormRegularityLocal NormRegularityBilinear
  NormDifferentialLinear NormDifferentialArithmetic NormDifferentialSubtraction
  NormDifferentialScalarProduct NormDifferentialLocalAgreement NormDifferentialDirectional
  NormHigherCurveDerivativeUP ProductInnerDifferential NormDifferentialLocal.
From Allard Require Import AllardRadialScalarCutoff.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceProfile.
Variable R : realType.
Local Notation abs := (fun t : R^o => `|t|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation coef := (@scalar_coefficient_linear_map R R^o).

(** Source for [allard_slice_smooth]: Federer 3.1.11, p. 220: p is of
    class ∞ on R and p'(s) is the coefficient of its differential at s.
    Definition. *)
Definition allard_slice_smooth (p p' : R^o -> R^o) : Prop :=
  norm_class_all_orders hAbs hAbs setT p /\
  forall s, has_norm_differential abs abs setT p s (coef (p' s)).

(** Source for [allard_slice_ramp]: Allard 4.10(1), proof, p. 442: the
    function γ_h, written as min {1, max {0, (s − r)/h}}. Definition. *)
Definition allard_slice_ramp (r h s : R) : R :=
  Num.min 1 (Num.max 0 ((s - r) / h)).

(** Source for [allard_slice_ramp_derivative]: Allard 4.10(1), proof,
    p. 442: h^{-1} on (r, r + h) and zero elsewhere, the derivative of γ_h
    off {r, r + h}. Definition. *)
Definition allard_slice_ramp_derivative (r h s : R) : R :=
  if (r < s) && (s < r + h) then h^-1 else 0.

Local Lemma slice_interior (A : R^o -> Prop) (x : R^o) (d : R) :
  0 < d -> (forall y : R^o, `|y - x| < d -> A y) -> norm_domain_interior abs A x.
Proof.
move=> positive_d inside; exists d; split=> // t small.
by apply: inside; rewrite addrC addKr.
Qed.

Local Lemma slice_whole_interior (x : R^o) : norm_domain_interior abs setT x.
Proof. by exists 1; split; first exact: ltr01. Qed.

Local Lemma slice_coef_bounded (a : R) : norm_bounded_linear abs abs (coef a).
Proof.
exists `|a|; split; first exact: normr_ge0.
by move=> t; change (`|t * a| <= `|a| * `|t|); rewrite normrM mulrC.
Qed.

Local Lemma slice_coefE (a t : R) : coef a t = t * a.
Proof. by []. Qed.

Local Lemma slice_coef_inj (a b : R) : coef a = coef b -> a = b.
Proof.
move=> equal; have value := congr1 (fun L : Hom R^o R^o => L 1) equal.
by move: value; change (1 * a = 1 * b -> a = b); rewrite !mul1r.
Qed.

(** Source for [allard_slice_smooth_const]: Federer 3.1.11, p. 220:
    constants. Supporting lemma. *)
Lemma allard_slice_smooth_const (c : R) :
  allard_slice_smooth (fun _ => c) (fun _ => 0).
Proof.
split=> [k|s].
  exact: (@norm_class_constant R R^o R^o abs abs hAbs hAbs setT c k
    (fun x _ => slice_whole_interior x)).
have zero := @norm_differential_constant R R^o R^o abs abs hAbs hAbs setT s c
  (slice_whole_interior s).
have -> : coef 0 = 0 by apply: hom_ext=> t; rewrite slice_coefE mulr0.
exact: zero.
Qed.

(** Source for [allard_slice_smooth_affine]: Federer 3.1.11, p. 220:
    affine maps. Supporting lemma. *)
Lemma allard_slice_smooth_affine (a b : R) :
  allard_slice_smooth (fun s => a * s + b) (fun _ => a).
Proof.
have linear k := @norm_class_linear R R^o R^o abs abs hAbs hAbs setT
  (coef a) k (fun x _ => slice_whole_interior x) (slice_coef_bounded a).
have constant k := @norm_class_constant R R^o R^o abs abs hAbs hAbs setT b k
  (fun x _ => slice_whole_interior x).
split=> [k|s].
  apply: (norm_class_domain_agreement (f := fun s : R^o => coef a s + b)).
    by move=> s _; rewrite slice_coefE mulrC.
  exact: norm_class_add (linear k) (constant k).
have sum := norm_differential_add hAbs
  (@norm_differential_linear R R^o R^o abs abs hAbs hAbs setT s (coef a)
    (slice_whole_interior s) (slice_coef_bounded a))
  (@norm_differential_constant R R^o R^o abs abs hAbs hAbs setT s b
    (slice_whole_interior s)).
rewrite addr0 in sum.
apply: (norm_differential_domain_agreement (f := fun s : R^o => coef a s + b) hAbs _ sum).
by move=> t _; rewrite slice_coefE mulrC.
Qed.

(** Source for [allard_slice_smooth_comp]: Federer 3.1.11, p. 220:
    composition and the chain rule. Supporting lemma. *)
Lemma allard_slice_smooth_comp (p p' q q' : R^o -> R^o) :
  allard_slice_smooth p p' -> allard_slice_smooth q q' ->
  allard_slice_smooth (fun s => q (p s)) (fun s => q' (p s) * p' s).
Proof.
move=> [class_p diff_p] [class_q diff_q]; split=> [k|s].
  exact: (@norm_class_compose_on R R^o R^o R^o abs abs abs hAbs hAbs hAbs
    setT setT p q k (fun _ _ => Logic.I) (class_p k) (class_q k)).
have chain := @norm_differential_compose_on R R^o R^o R^o abs abs abs
  hAbs hAbs hAbs setT setT p q s (coef (p' s)) (coef (q' (p s)))
  (fun _ _ => Logic.I) (diff_p s) (diff_q (p s)).
suff -> : coef (q' (p s) * p' s) = hom_comp (coef (q' (p s))) (coef (p' s)) by [].
apply: hom_ext=> t; change (t * (q' (p s) * p' s) = (t * p' s) * q' (p s)).
by ring.
Qed.

(** Source for [allard_slice_smooth_mul]: Federer 3.1.11, pp. 220–222:
    products and the Leibniz rule. Supporting lemma. *)
Lemma allard_slice_smooth_mul (p p' q q' : R^o -> R^o) :
  allard_slice_smooth p p' -> allard_slice_smooth q q' ->
  allard_slice_smooth (fun s => p s * q s) (fun s => p' s * q s + p s * q' s).
Proof.
move=> [class_p diff_p] [class_q diff_q]; split=> [k|s].
  exact: (@norm_class_scalar_product R R^o R^o abs abs hAbs hAbs setT p q k
    (class_p k) (class_q k)).
have product := @norm_differential_scalar_product R R^o R^o abs abs hAbs hAbs setT
  p q s (coef (p' s)) (coef (q' s)) (diff_p s) (diff_q s).
suff -> : coef (p' s * q s + p s * q' s) =
    scalar_vector_product_linear_term (p s) (q s) (coef (p' s)) (coef (q' s)) by [].
apply: hom_ext=> t; rewrite /scalar_vector_product_linear_term.
change (t * (p' s * q s + p s * q' s) = (t * p' s) * q s + p s * (t * q' s)).
by ring.
Qed.

(** Source for [allard_slice_smooth_add]: Federer 3.1.11, p. 220: sums.
    Supporting lemma. *)
Lemma allard_slice_smooth_add (p p' q q' : R^o -> R^o) :
  allard_slice_smooth p p' -> allard_slice_smooth q q' ->
  allard_slice_smooth (fun s => p s + q s) (fun s => p' s + q' s).
Proof.
move=> [class_p diff_p] [class_q diff_q]; split=> [k|s].
  exact: norm_class_add (class_p k) (class_q k).
have sum := norm_differential_add hAbs (diff_p s) (diff_q s).
suff -> : coef (p' s + q' s) = coef (p' s) + coef (q' s) by [].
by apply: hom_ext=> t; change (t * (p' s + q' s) = t * p' s + t * q' s); ring.
Qed.

(** Source for [allard_slice_smooth_ext]: equal functions with equal
    derivative coefficients. Supporting lemma. *)
Lemma allard_slice_smooth_ext (p p' q q' : R^o -> R^o) :
  allard_slice_smooth p p' -> (forall s, p s = q s) -> (forall s, p' s = q' s) ->
  allard_slice_smooth q q'.
Proof.
move=> smooth_p equal equal'.
have -> : q = p by apply: funext=> s; rewrite equal.
by have -> : q' = p' by apply: funext=> s; rewrite equal'.
Qed.

(** Source for [allard_slice_smooth_local]: Federer 3.1.1, p. 209: the
    derivative coefficient of a smooth function at s is determined by its
    values near s. Supporting lemma. *)
Lemma allard_slice_smooth_local (p p' q q' : R^o -> R^o) (s d : R) :
  allard_slice_smooth p p' -> allard_slice_smooth q q' -> 0 < d ->
  (forall t, `|t - s| < d -> p t = q t) -> p' s = q' s.
Proof.
move=> [_ diff_p] [_ diff_q] positive_d agree.
apply: slice_coef_inj; apply: (norm_differential_unique hAbs hAbs (diff_p s)).
apply: (norm_differential_local_agreement (r := d) hAbs _ _ _ (diff_q s))=> // t small.
by symmetry; apply: agree; rewrite addrC addKr.
Qed.

(** Source for [allard_slice_step]: a smooth step β with β = 0 on
    (−∞, 0], β = 1 on [1, ∞), 0 ≤ β ≤ 1 and bounded derivative,
    obtained from the plateau bump [allard_radial_scalar_cutoff].
    Supporting lemma. *)
Lemma allard_slice_step :
  exists (beta beta' : R^o -> R^o) (M : R),
    [/\ 0 < M, allard_slice_smooth beta beta',
      (forall s, 0 <= beta s <= 1) /\ (forall s, `|beta' s| <= M),
      (forall s, s <= 0 -> beta s = 0) /\ (forall s, s < 0 -> beta' s = 0) &
      forall s, 1 <= s -> beta s = 1 /\ beta' s = 0].
Proof.
have [d [M [positive_M range plateau off [smooth_chi [bound_d diff_chi]]]]] :=
  @allard_radial_scalar_cutoff_laws R.
pose chi := @allard_radial_scalar_cutoff R.
have smooth_chi' : allard_slice_smooth chi d by [].
pose q (s : R^o) : R^o := 1 - chi (s + 1).
pose q' (s : R^o) : R^o := - d (s + 1).
have smooth_q : allard_slice_smooth q q'.
  have shift := allard_slice_smooth_comp (allard_slice_smooth_affine 1 1) smooth_chi'.
  have negative := allard_slice_smooth_comp shift (allard_slice_smooth_affine (-1) 1).
  apply: (allard_slice_smooth_ext negative)=> s.
    by rewrite /q mul1r mulN1r addrC.
  by rewrite /q' mul1r !mulr1 mulN1r.
pose beta (s : R^o) : R^o := if -2 < s then q s else 0.
pose beta' (s : R^o) : R^o := if -2 < s then q' s else 0.
have q_zero s : -2 < s -> s < 0 -> q s = 0.
  move=> lower upper; rewrite /q /chi plateau ?subrr //.
  by rewrite ler_norml; apply/andP; split; lra.
have beta_zero s : s < 0 -> beta s = 0.
  by move=> negative; rewrite /beta; case: ifP=> // lower; rewrite q_zero.
have zero_smooth := allard_slice_smooth_const 0.
have class_beta : norm_class_all_orders hAbs hAbs setT beta.
  move=> k; apply: norm_class_local=> a _.
  case: (ltrP (-2) a)=> [lower|upper].
  - exists (fun s : R^o => -2 < s); split=> //; split=> //.
    apply: (norm_class_domain_agreement (f := q)).
      by move=> s hs; rewrite /beta hs.
    apply: (norm_class_open_restriction (A := setT))=> //; last exact: smooth_q.1 k.
    move=> s hs; apply: (slice_interior (d := s + 2)); first lra.
    by move=> y; rewrite ltr_norml; lra.
  - exists (fun s : R^o => s < 0); split; first lra; split=> //.
    apply: (norm_class_domain_agreement (f := fun _ => 0)).
      by move=> s hs; rewrite beta_zero.
    apply: (norm_class_open_restriction (A := setT))=> //; last exact: zero_smooth.1 k.
    move=> s hs; apply: (slice_interior (d := - s)); first lra.
    by move=> y; rewrite ltr_norml; lra.
have diff_beta s : has_norm_differential abs abs setT beta s (coef (beta' s)).
  case: (ltrP (-2) s)=> [lower|upper].
  - rewrite /beta' lower.
    apply: (norm_differential_local_agreement (r := s + 2) hAbs _ _ _ (smooth_q.2 s)).
    + lra.
    + by [].
    + move=> t small _; rewrite /beta.
      by move: small; rewrite ltr_norml=> /andP [small _]; case: ifP=> //; lra.
  - have -> : beta' s = 0 by rewrite /beta' ltNge upper.
    apply: (norm_differential_local_agreement (r := 1) hAbs _ _ _ (zero_smooth.2 s)).
    + exact: ltr01.
    + by [].
    + move=> t small _; rewrite beta_zero //.
      by move: small; rewrite ltr_norml=> /andP [_ small]; lra.
have smooth_beta : allard_slice_smooth beta beta' by split.
exists beta, beta', M; split=> //.
- split=> s.
  + rewrite /beta; case: ifP=> _; last by rewrite lexx ler01.
    by have := range (s + 1); rewrite /q /chi; move=> /andP [lo hi]; apply/andP; split; lra.
  + rewrite /beta'; case: ifP=> _; last by rewrite normr0 ltW.
    by rewrite /q' normrN.
- split; first by move=> s nonpositive; rewrite /beta; case: ifP=> // lower; rewrite /q /chi
    plateau ?subrr // ler_norml; apply/andP; split; lra.
  move=> s negative.
  rewrite (allard_slice_smooth_local (q := fun _ => 0) (q' := fun _ => 0)
    (d := - s) smooth_beta zero_smooth) //; first lra.
  move=> t; rewrite ltr_norml=> /andP [_ small]; apply: beta_zero; lra.
- move=> s large; have lower : -2 < s by lra.
  have outside : 2 <= `|s + 1| by rewrite ger0_norm; lra.
  have [chi0 d0] := off _ outside.
  by rewrite /beta /beta' lower /q /q' /chi chi0 d0 subr0 oppr0.
Qed.

Section Profiles.
Variables beta beta' : R^o -> R^o.
Variable M : R.
Hypothesis positive_M : 0 < M.
Hypothesis smooth_beta : allard_slice_smooth beta beta'.
Hypothesis range_beta : forall s, 0 <= beta s <= 1.
Hypothesis bound_beta' : forall s, `|beta' s| <= M.
Hypothesis zero_beta : forall s, s <= 0 -> beta s = 0.
Hypothesis zero_beta' : forall s, s < 0 -> beta' s = 0.
Hypothesis one_beta : forall s, 1 <= s -> beta s = 1 /\ beta' s = 0.
Variables r h e : R.
Hypothesis positive_h : 0 < h.
Hypothesis positive_e : 0 < e.
Hypothesis small_e : 2 * e <= h.

Local Notation u s := (beta ((s - r) / e) * ((s - r) / h)).
Local Notation u' s := (beta' ((s - r) / e) / e * ((s - r) / h) + beta ((s - r) / e) / h).
Local Notation c s := (beta ((s - r - h) / e + 1)).
Local Notation c' s := (beta' ((s - r - h) / e + 1) / e).

Definition allard_slice_profile (s : R^o) : R^o := (1 - c s) * u s + c s.

Definition allard_slice_profile_derivative (s : R^o) : R^o :=
  (1 - c s) * u' s + c' s * (1 - u s).

Local Lemma profile_smooth :
  allard_slice_smooth allard_slice_profile allard_slice_profile_derivative.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
have inner := allard_slice_smooth_affine e^-1 (- r / e).
have step := allard_slice_smooth_comp inner smooth_beta.
have ramp := allard_slice_smooth_affine h^-1 (- r / h).
have smooth_u := allard_slice_smooth_mul step ramp.
have outer := allard_slice_smooth_affine e^-1 (- (r + h) / e + 1).
have step' := allard_slice_smooth_comp outer smooth_beta.
have complement := allard_slice_smooth_add (allard_slice_smooth_const 1)
  (allard_slice_smooth_comp step' (allard_slice_smooth_affine (-1) 0)).
have product := allard_slice_smooth_mul complement smooth_u.
have E1 s : e^-1 * s + - r / e = (s - r) / e by ring.
have E2 s : h^-1 * s + - r / h = (s - r) / h by ring.
have E3 s : e^-1 * s + (- (r + h) / e + 1) = (s - r - h) / e + 1 by ring.
apply: (allard_slice_smooth_ext (allard_slice_smooth_add product step'))=> s.
- by rewrite /allard_slice_profile E1 E2 E3 mulN1r addr0.
- by rewrite /allard_slice_profile_derivative E1 E2 E3; ring.
Qed.

Local Lemma u_low s : s <= r -> u s = 0 /\ u' s = 0.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
move=> low; have nonpositive : (s - r) / e <= 0.
  by rewrite pmulr_lle0 ?invr_gt0 //; lra.
rewrite zero_beta // mul0r mul0r addr0; split=> //.
case: (ltrP s r)=> [strict|equal].
  by rewrite zero_beta' ?mul0r //; rewrite pmulr_llt0 ?invr_gt0 //; lra.
have -> : s - r = 0 by lra.
by rewrite !mul0r mulr0.
Qed.

Local Lemma u_high s : r + e <= s -> u s = (s - r) / h /\ u' s = h^-1.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
move=> high; have large : 1 <= (s - r) / e.
  by rewrite ler_pdivlMr // mul1r; lra.
have [-> ->] := one_beta large.
by rewrite mul1r mul0r mul0r add0r div1r.
Qed.

Local Lemma c_low s : s < r + h - e -> c s = 0 /\ c' s = 0.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
move=> low; have negative : (s - r - h) / e + 1 < 0.
  rewrite -ltrBrDr sub0r ltr_pdivrMr // mulN1r; lra.
by rewrite zero_beta ?(ltW negative) // zero_beta' // mul0r.
Qed.

Local Lemma c_high s : r + h <= s -> c s = 1 /\ c' s = 0.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
move=> high; have large : 1 <= (s - r - h) / e + 1.
  by rewrite lerDr divr_ge0 //; [lra | exact: ltW].
by have [-> ->] := one_beta large; rewrite mul0r.
Qed.

Local Lemma u_range s : s < r + h -> 0 <= u s <= 1.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
move=> below; case: (lerP s r)=> [low|high].
  by rewrite (u_low low).1 lexx ler01.
have /andP [lo hi] : 0 <= (s - r) / h <= 1.
  apply/andP; split; first by rewrite divr_ge0 //; lra.
  by rewrite ler_pdivrMr // mul1r; lra.
have /andP [blo bhi] := range_beta ((s - r) / e).
apply/andP; split; first exact: mulr_ge0.
by rewrite -(mul1r 1) ler_pM.
Qed.

Local Lemma u'_bound s : `|u' s| <= (M + 1) / h.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
pose t := (s - r) / e.
case: (ltrP t 0)=> [negative|nonnegative].
  have low : s <= r by move: negative; rewrite /t pmulr_llt0 ?invr_gt0 // => ?; lra.
  by rewrite (u_low low).2 normr0 divr_ge0 //; [lra | exact: ltW].
have value : u' s = (beta' t * t + beta t) / h.
  rewrite /t; field.
  by rewrite !gt_eqF.
rewrite value normrM normfV (gtr0_norm positive_h) ler_pM2r ?invr_gt0 //.
case: (ltrP t 1)=> [inside|outside].
  have := bound_beta' t; rewrite ler_norml=> /andP [lo hi].
  have /andP [blo bhi] := range_beta t.
  by rewrite ler_norml; apply/andP; split; nra.
have [-> ->] := one_beta outside.
by rewrite mul0r add0r normr1; lra.
Qed.

Local Lemma profile_derivative_bound s :
  `|allard_slice_profile_derivative s| <= (2 * M + 1) / h.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
have weaker : (M + 1) / h <= (2 * M + 1) / h by rewrite ler_pM2r ?invr_gt0 //; lra.
pose tau := (s - r - h) / e + 1.
have /andP [clo chi] := range_beta tau.
case: (ltrP tau 0)=> [negative|nonnegative].
  have low : s < r + h - e.
    by move: negative; rewrite /tau -ltrBrDr sub0r ltr_pdivrMr // mulN1r => ?; lra.
  have [_ hc'] := c_low low.
  rewrite /allard_slice_profile_derivative hc' mul0r addr0 normrM.
  apply: le_trans weaker; rewrite -[X in _ <= X]mul1r.
  apply: ler_pM; [exact: normr_ge0 | exact: normr_ge0 | | exact: u'_bound].
  by rewrite ger0_norm; lra.
have tauE : tau * e = s - r - h + e by rewrite /tau; field; rewrite gt_eqF.
case: (ltrP tau 1)=> [inside|outside]; last first.
  have high : r + h <= s by nra.
  have [hc hc'] := c_high high.
  rewrite /allard_slice_profile_derivative hc hc' subrr !mul0r addr0 normr0.
  by apply: divr_ge0; [lra | exact: ltW].
have [high low] : r + e <= s /\ s < r + h by split; nra.
have [hu hu'] := u_high high.
have value : allard_slice_profile_derivative s =
    ((1 - beta tau) + beta' tau * (1 - tau)) / h.
  rewrite /allard_slice_profile_derivative hu hu' /tau; field.
  by rewrite !gt_eqF.
rewrite value normrM normfV (gtr0_norm positive_h) ler_pM2r ?invr_gt0 //.
have := bound_beta' tau; rewrite ler_norml=> /andP [lo hi].
by rewrite ler_norml; apply/andP; split; nra.
Qed.

(** Source for [allard_slice_profile_laws]: Allard 4.10(1), proof,
    p. 442: φ is smooth, φ = 0 with φ' = 0 on (−∞, r], φ = 1 with
    φ' = 0 on [r + h, ∞), |φ| ≤ 1 and |φ'| ≤ (2M + 1)/h. Supporting
    lemma. *)
Lemma allard_slice_profile_laws :
  [/\ allard_slice_smooth allard_slice_profile allard_slice_profile_derivative,
    forall s, s <= r ->
      allard_slice_profile s = 0 /\ allard_slice_profile_derivative s = 0,
    forall s, r + h <= s ->
      allard_slice_profile s = 1 /\ allard_slice_profile_derivative s = 0 &
    forall s, `|allard_slice_profile s| <= 1 /\
      `|allard_slice_profile_derivative s| <= (2 * M + 1) / h].
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
split; first exact: profile_smooth.
- move=> s low; rewrite /allard_slice_profile /allard_slice_profile_derivative.
  have [-> ->] := u_low low.
  have [-> ->] : c s = 0 /\ c' s = 0 by apply: c_low; lra.
  by rewrite !(mulr0, mul0r, addr0).
- move=> s high; rewrite /allard_slice_profile /allard_slice_profile_derivative.
  by have [-> ->] := c_high high; rewrite subrr !mul0r !add0r.
- move=> s; split; last exact: profile_derivative_bound.
  case: (lerP (r + h) s)=> [high|below].
    rewrite /allard_slice_profile.
    by have [-> _] := c_high high; rewrite subrr mul0r add0r normr1.
  have /andP [ulo uhi] := u_range below.
  have /andP [clo chi] := range_beta ((s - r - h) / e + 1).
  rewrite /allard_slice_profile ger0_norm; first nra.
  by apply: addr_ge0=> //; apply: mulr_ge0=> //; lra.
Qed.

(** Source for [allard_slice_profile_eventually]: Allard 4.10(1), proof,
    p. 442: if r + e ≤ s < r + h − e, then φ(s) = (s − r)/h and
    φ'(s) = h^{-1}. Supporting lemma. *)
Lemma allard_slice_profile_eventually s :
  r + e <= s -> s < r + h - e ->
  allard_slice_profile s = (s - r) / h /\ allard_slice_profile_derivative s = h^-1.
Proof.
have pM := positive_M; have ph := positive_h; have pe := positive_e; have se := small_e.
move=> high low; have [hu hu'] := u_high high; have [hc hc'] := c_low low.
rewrite /allard_slice_profile /allard_slice_profile_derivative hu hu' hc hc'.
by rewrite subr0 !mul1r addr0 mul0r addr0.
Qed.

End Profiles.

(** Source for [allard_slice_profiles]: Allard 4.10(1), proof, p. 442:
    “Approximating γ_h by such φ with φ → γ_h uniformly and φ' → γ_h'
    boundedly off {r, r + h} … the sets {f = r} and {f = r + h} are
    handled by the choice of approximations from the appropriate side”.
    There are smooth φ_j with φ_j = 0, φ_j' = 0 on (−∞, r],
    φ_j = 1, φ_j' = 0 on [r + h, ∞), |φ_j| ≤ 1, |φ_j'| ≤ C/h, and for
    each s eventually φ_j(s) = γ_h(s) and φ_j'(s) = h^{-1} if r < s < r + h,
    φ_j'(s) = 0 otherwise. Supporting lemma. *)
Theorem allard_slice_profiles (r h : R) : 0 < h ->
  exists (phi phi' : nat -> R^o -> R^o) (C : R),
    0 < C /\ [/\ forall j, allard_slice_smooth (phi j) (phi' j),
      forall j s, s <= r -> phi j s = 0 /\ phi' j s = 0,
      forall j s, r + h <= s -> phi j s = 1 /\ phi' j s = 0,
      forall j s, `|phi j s| <= 1 /\ `|phi' j s| <= C / h &
      forall s, exists j0, forall j, (j0 <= j)%N ->
        phi j s = allard_slice_ramp r h s /\
        phi' j s = allard_slice_ramp_derivative r h s].
Proof.
move=> positive_h.
have [beta [beta' [M [positive_M smooth_beta [range_beta bound_beta']
    [zero_beta zero_beta'] one_beta]]]] := allard_slice_step.
pose e (j : nat) := h / (j.+2)%:R.
have positive_e j : 0 < e j by rewrite divr_gt0 // ltr0n.
have small_e j : 2 * e j <= h.
  rewrite /e mulrA ler_pdivrMr ?ltr0n // mulrC ler_pM2l //.
  by rewrite ler_nat.
pose laws j := @allard_slice_profile_laws beta beta' M positive_M smooth_beta range_beta
  bound_beta' zero_beta zero_beta' one_beta r h (e j) positive_h (positive_e j) (small_e j).
exists (fun j => allard_slice_profile beta r h (e j)),
  (fun j => allard_slice_profile_derivative beta beta' r h (e j)), (2 * M + 1).
split; first lra.
split.
- by move=> j; have [] := laws j.
- by move=> j; have [] := laws j.
- by move=> j; have [] := laws j.
- by move=> j; have [] := laws j.
move=> s.
case: (lerP s r)=> [low|above].
  exists 0%N=> j _; have [_ zero _ _] := laws j; have [-> ->] := zero s low.
  have nonpositive : (s - r) / h <= 0 by rewrite pmulr_lle0 ?invr_gt0 // subr_le0.
  rewrite /allard_slice_ramp /allard_slice_ramp_derivative ltNge low /=.
  by rewrite (max_l nonpositive) (min_r ler01).
case: (lerP (r + h) s)=> [high|below].
  exists 0%N=> j _; have [_ _ one _] := laws j; have [-> ->] := one s high.
  have large : 1 <= (s - r) / h by rewrite ler_pdivlMr // mul1r; lra.
  rewrite /allard_slice_ramp /allard_slice_ramp_derivative.
  have -> : (s < r + h) = false by apply/negbTE; rewrite -leNgt.
  rewrite andbF.
  by rewrite (max_r (le_trans ler01 large)) (min_l large).
pose m := Num.min (s - r) (r + h - s).
have positive_m : 0 < m by rewrite lt_min; apply/andP; split; lra.
have nonnegative : 0 <= h / m by rewrite divr_ge0 //; [exact: ltW | exact: ltW].
exists (Num.bound (h / m)).
move=> j large.
have bound_j : h / m < (j.+2)%:R.
  apply: lt_le_trans (archi_boundP nonnegative) _.
  by rewrite ler_nat; apply: leq_trans large _; rewrite -addn2 leq_addr.
have small : e j < m.
  rewrite /e ltr_pdivrMr ?ltr0n // mulrC -ltr_pdivrMr //.
have [m1 m2] : m <= s - r /\ m <= r + h - s by split; rewrite ge_min lexx ?orbT.
have high : r + e j <= s by lra.
have low : s < r + h - e j by lra.
have [hphi hphi'] := allard_slice_profile_eventually positive_M zero_beta zero_beta'
  one_beta positive_h (positive_e j) (small_e j) high low.
have [lo hi] : 0 <= (s - r) / h /\ (s - r) / h <= 1.
  split; first by rewrite divr_ge0 //; lra.
  by rewrite ler_pdivrMr // mul1r; lra.
rewrite hphi hphi' /allard_slice_ramp /allard_slice_ramp_derivative above below.
by rewrite (max_r lo) (min_r hi).
Qed.

End SliceProfile.
