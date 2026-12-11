(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    proof of 4.6 (lem:lower-mass), lines 1027–1036 of the manuscript: the
    radial cut-off φ(y) = γ(|y - a|) for y ∈ R^{n+1}, where γ is the
    function of class ∞ of [hsys_cutoff] (HsysCutoff.v). The text asserts
    that φ is of class ∞, 0 <= φ <= 1, spt φ ⊆ U(a, s), φ(y) = 1 for
    |y - a| <= t, and 4.6(grad):

      |grad φ(y)| <= 2 (s - t)^{-1},
      grad φ(y) = 0 unless t < |y - a| < s.

    The general part treats y |-> γ(|y - a|) for any γ of class ∞ which
    is constant on (-∞, t] with t > 0; it is also used, with a = 0, for
    the map ψ of the proof of 4.7 (HsysBoundedPsi.v). Class ∞ is
    Federer 3.1.11, p. 220 ([norm_class_all_orders]); the norm is of class
    ∞ on R^d \ {0} by Federer 5.2.10, p. 545 (the power r^λ with λ = 1),
    and near y = a the function φ is constant, since γ is constant on
    (-∞, t]. Classes are local by Federer 3.1.11, pp. 219–220. The
    differential of |·| away from 0 is Federer 3.2.13, p. 250, and the
    gradient is that of Federer 3.1.1, p. 209:
    Dφ(y)(w) = w • grad φ(y). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  Bilinear InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities
  HilbertFormCompactness InnerNormDifferential NormDifferentialUP
  NormDifferentialLocal NormDifferentialLinear NormDifferentialArithmetic
  NormDifferentialSubtraction NormDifferentialChain
  NormDifferentialDirectional NormClassOneUP NormClassHigherUP
  NormClassHigherLocal ContinuousMultilinearUP ContinuousMultilinearSealed
  NormRegularity NormRegularityOperations RealPower LaplacianRadialPower
  NormHigherCurveDerivativeUP RealCurveDerivativeUP NormOpenDomainLaws
  RealCurvePolynomialDerivatives DifferentialGradientUP MetricClosedBalls.
From Kolasinski2026 Require Import HsysCutoff HsysPushCutoffs.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ExtremumDerivative.
Variable R : realType.

(** Source for [hsys_derivative_max_zero]: Federer 2.9.19, p. 163: if g
    has the derivative v at x and g(x) is the largest value of g, then
    v = 0 (both one-sided difference quotients have opposite signs).
    Supporting lemma for 4.6(grad) and for ψ in the proof of 4.7. *)
Lemma hsys_derivative_max_zero (g : R -> R) (x v : R) :
  has_real_curve_derivative g x v -> (forall y, g y <= g x) -> v = 0.
Proof.
move=> hv hmax; apply/eqP; apply: contraT => hv0.
have he : 0 < `|v| by rewrite normr_gt0.
have [d [hd hq]] := hv `|v| he.
have hh2 : 0 < d / 2 by rewrite divr_gt0.
have hd2 : d / 2 < d by rewrite ltr_pdivrMr // ltr_pMr // ltr1n.
have [hvp|hvn] := ltP 0 v.
- have hb := hq (d / 2); rewrite gtr0_norm // hh2 hd2 /= in hb.
  have hneg : (g (x + d / 2) - g x) / (d / 2) <= 0.
    by rewrite pmulr_lle0 ?invr_gt0 // subr_le0.
  move: (hb isT); rewrite ler0_norm ?subr_le0 ?(le_trans hneg) ?ltW //.
  by rewrite gtr0_norm //; lra.
- have hvn' : v < 0.
    by rewrite lt_neqAle hvn andbT; apply: contra hv0 => /eqP ->.
  have hb := hq (- (d / 2)).
  rewrite normrN gtr0_norm // hh2 hd2 /= in hb.
  have hpos : 0 <= (g (x + - (d / 2)) - g x) / (- (d / 2)).
    rewrite invrN mulrN -mulNr; apply: mulr_ge0; last by rewrite invr_ge0 ltW.
    by rewrite oppr_ge0 subr_le0.
  move: (hb isT); rewrite ger0_norm ?subr_ge0 ?(le_trans _ hpos) ?ltW //.
  by rewrite ltr0_norm //; lra.
Qed.

(** Source for [hsys_derivative_min_zero]: Federer 2.9.19, p. 163: if
    g(x) is the least value of g, the derivative of g at x vanishes.
    Supporting lemma for 4.6(grad) and for ψ in the proof of 4.7. *)
Lemma hsys_derivative_min_zero (g : R -> R) (x v : R) :
  has_real_curve_derivative g x v -> (forall y, g x <= g y) -> v = 0.
Proof.
move=> hv hmin.
have hv' : has_real_curve_derivative (fun y => - g y) x (- v).
  move=> e he; have [d [hd hq]] := hv e he; exists d; split=> // h hh.
  have -> : (- g (x + h) - - g x) / h - - v = - ((g (x + h) - g x) / h - v).
    by ring.
  by rewrite normrN; exact: hq.
have h0 : - v = 0 by apply: (hsys_derivative_max_zero hv') => y; rewrite lerN2.
by apply/eqP; rewrite -oppr_eq0 h0.
Qed.

End ExtremumDerivative.
Section RadialProfile.
Variables (R : realType) (d : nat).
Local Notation Y := (R_n R d).
Local Notation hY := (@euclidean_inner_productP R d).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation dotY := (@euclidean_inner_product R d).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).

Variables (gamma dgamma : R -> R) (t c : R) (a : Y).
Hypothesis ht : 0 < t.
Hypothesis hgs : norm_class_all_orders GS GS (fun _ => True)
  (gamma : R^o -> R^o).
Hypothesis hgd : forall x, has_real_curve_derivative gamma x (dgamma x).
Hypothesis hgc : forall x, x <= t -> gamma x = c.

(** Source for [hsys_radial]: proof of 4.6, φ(y) = γ(|y - a|) for
    y ∈ R^{n+1} (here R^d). *)
Definition hsys_radial (y : Y) : R := gamma (NY (y - a)).

(** Source for [hsys_radial_differential]: the differential of φ,
    Dφ(y)(w) = γ'(|y - a|) |y - a|^{-1} (y - a) • w, by the chain rule of
    Federer 3.1.1(2), p. 210, and the differential of the norm, Federer
    3.2.13, p. 250 ([inner_norm_gradient]); at y = a the value is 0. *)
Definition hsys_radial_differential (y : Y) : Hom Y R^o :=
  dgamma (NY (y - a)) *: inner_norm_gradient hY (y - a).

(** Source for [hsys_radial_gradient]: grad φ(y) =
    γ'(|y - a|) |y - a|^{-1} (y - a), the gradient of Federer 3.1.1,
    p. 209, of φ at y; it is 0 at y = a. *)
Definition hsys_radial_gradient (y : Y) : Y :=
  (dgamma (NY (y - a)) / NY (y - a)) *: (y - a).

(** Source for [hsys_identity_hom]: the identity map of R^d as a member
    of Hom(R^d, R^d), Federer 1.1.1. Supporting definition. *)
Definition hsys_identity_hom : Hom Y Y :=
  @HomMap R Y Y (fun y => y) (introT (asboolP _) (fun _ _ _ => erefl)).

(** Source for [hsys_identity_bounded]: the identity is a bounded linear
    map, Federer 3.1.1, p. 209. Supporting lemma. *)
Lemma hsys_identity_bounded : norm_bounded_linear NY NY hsys_identity_hom.
Proof. by exists 1; split=> // h; rewrite mul1r. Qed.

(** Source for [hsys_translation_all_orders]: the translation
    y |-> y - a is of class ∞, Federer 3.1.11, p. 221 (affine maps). *)
Lemma hsys_translation_all_orders :
  norm_class_all_orders hNY hNY (fun _ => True) (fun y : Y => y - a).
Proof.
move=> k; apply: norm_class_subtract.
  have h := norm_class_linear hNY hNY k
    (fun x _ => norm_full_domain_interior NY x) hsys_identity_bounded.
  exact: h.
exact: (@norm_class_constant R Y Y NY NY hNY hNY (fun _ => True) a k
  (fun x _ => norm_full_domain_interior NY x)).
Qed.

(** Source for [hsys_norm_all_orders]: Federer 5.2.10, p. 545, with
    λ = 1 ([federer_5_2_10_power_smooth]): y |-> |y| is of class ∞ on
    R^d \ {0}. *)
Lemma hsys_norm_all_orders :
  norm_class_all_orders hNY GS (fun y : Y => is_true (y != 0))
    (fun y => (NY y : R^o)).
Proof.
move=> k; have h := @federer_5_2_10_power_smooth R d 1 k.
apply: (norm_class_domain_agreement _ h) => y _.
by rewrite real_power_one_exponent // inner_norm_nonnegative.
Qed.

(** Source for [hsys_punctured_interior]: R^d \ {a} is open, Federer
    2.8.1. Supporting lemma. *)
Lemma hsys_punctured_interior (y : Y) : y != a ->
  norm_domain_interior NY (fun x : Y => is_true (x != a)) y.
Proof.
move=> hy; exists (NY (y - a)); split; first by rewrite inner_norm_gt0 subr_eq0.
move=> h hh; apply/eqP => e; move: hh.
by rewrite -e opprD addrA subrr add0r inner_normN ltxx.
Qed.

(** Source for [hsys_ball_interior]: the open ball U(a, t) is open,
    Federer 2.8.1. Supporting lemma. *)
Lemma hsys_ball_interior (y : Y) : NY (y - a) < t ->
  norm_domain_interior NY (fun x : Y => NY (x - a) < t) y.
Proof.
move=> hy; exists (t - NY (y - a)); split; first by rewrite subr_gt0.
move=> h hh; change (NY (y + h - a) < t); rewrite addrAC.
apply: le_lt_trans (inner_norm_triangle hY _ _) _; lra.
Qed.

(** Source for [hsys_radial_constant]: φ(y) = γ(|y - a|) = c whenever
    |y - a| <= t, since γ is constant on (-∞, t]. *)
Lemma hsys_radial_constant (y : Y) : NY (y - a) <= t -> hsys_radial y = c.
Proof. exact: hgc. Qed.

(** Source for [hsys_radial_all_orders]: proof of 4.6, "φ is of class
    ∞": away from a, φ is the composite of the translation, the norm
    (class ∞ on R^d \ {0}, Federer 5.2.10, p. 545) and γ (Federer 3.1.11,
    p. 220, composition); on U(a, t), φ is constant. Classes are local,
    Federer 3.1.11, pp. 219–220 ([norm_class_higher_local]). *)
Lemma hsys_radial_all_orders : norm_class_all_orders hNY GS setT hsys_radial.
Proof.
move=> k.
apply: (@norm_class_higher_local R Y R^o NY NS hNY GS _ _ _
  (fun j => @ContinuousMultilinear.laws R j Y R^o NY NS hNY GS)) => y _.
have [hya|hya] := eqVneq y a.
- exists (fun x : Y => NY (x - a) < t); split.
    by rewrite hya subrr inner_norm0.
  split=> // .
  have h := @norm_class_constant R Y R^o NY NS hNY GS
    (fun x : Y => NY (x - a) < t) c k (@hsys_ball_interior).
  apply: (norm_class_domain_agreement _ h) => x hx.
  by rewrite /hsys_radial hgc // ltW.
- exists (fun x : Y => is_true (x != a)); split=> //; split=> //.
  have htr : norm_class hNY hNY (fun x : Y => is_true (x != a))
      (fun x => x - a) k.
    apply: (norm_class_open_restriction (A := fun _ => True)) => //.
      exact: hsys_punctured_interior.
    exact: hsys_translation_all_orders.
  have hn : norm_class hNY GS (fun x : Y => is_true (x != a))
      (fun x => (NY (x - a) : R^o)) k.
    apply: (norm_class_compose_on _ htr (hsys_norm_all_orders k)) => x hx.
    by rewrite subr_eq0.
  exact: (norm_class_compose_on _ hn (hgs k)).
Qed.

(** Source for [hsys_radial_differential_centre]: Dφ(a) = 0 in the
    formula of [hsys_radial_differential], since the differential of the
    norm is given by (x • w)/|x|, which vanishes for x = 0 (Federer
    3.2.13, p. 250). *)
Lemma hsys_radial_differential_centre : hsys_radial_differential a = 0.
Proof.
apply: hom_ext => w; rewrite hom_scaleE hom_zeroE subrr.
change (dgamma (NY 0) * ((NY 0)^-1 * dotY 0 w) = 0).
by rewrite inner_norm0 invr0 mul0r mulr0.
Qed.

(** Source for [hsys_radial_differentialP]: the differential of φ at y
    is [hsys_radial_differential] y: for y ≠ a by the chain rule of
    Federer 3.1.1(2), p. 210 ([norm_differential_chain]), the
    differential of the norm, Federer 3.2.13, p. 250
    ([inner_norm_differential]), and the derivative of γ; at y = a
    because φ is constant on U(a, t). *)
Lemma hsys_radial_differentialP (y : Y) :
  has_norm_differential NY NS setT hsys_radial y (hsys_radial_differential y).
Proof.
have [->|hya] := eqVneq y a.
  rewrite hsys_radial_differential_centre; split.
  - exact: norm_full_domain_interior.
  - exact: norm_bounded_linear_zero GS.
  - move=> e he; exists t; split=> // h _ hh.
    have e1 : gamma (NY (a + h - a)) = c.
      by apply: hgc; rewrite addrAC subrr add0r ltW.
    have e2 : gamma (NY (a - a)) = c.
      by apply: hgc; rewrite subrr inner_norm0 ltW.
    rewrite /= /hsys_radial e1 e2.
    have -> : c - c - (0 : Hom Y R^o) h = 0 by rewrite subrr; exact: subrr.
    rewrite normr0; apply: mulr_ge0; first exact: ltW.
    exact: inner_norm_nonnegative.
have htr : has_norm_differential NY NY setT (fun x : Y => x - a) y
    (hsys_identity_hom - 0).
  have hid := @norm_differential_linear R Y Y NY NY hNY hNY setT y
    hsys_identity_hom (norm_full_domain_interior NY y) hsys_identity_bounded.
  have hc := @norm_differential_constant R Y Y NY NY hNY hNY setT y a
    (norm_full_domain_interior NY y).
  exact: (norm_differential_subtract hNY hNY hid hc).
have hya0 : y - a != 0 by rewrite subr_eq0.
have hn := inner_norm_differential hY hya0.
have hc1 := norm_differential_chain hNY hNY GS htr hn.
have hg := real_curve_derivative_full_differential (hgd (NY (y - a))).
have hc2 := norm_differential_chain hNY GS GS hc1 hg.
have hc3 := norm_differential_restrict (B := setT)
  (fun x _ => conj (conj Logic.I Logic.I) Logic.I)
  (norm_full_domain_interior NY y) hc2.
suff <- : hom_comp (@scalar_coefficient_linear_map R R^o (dgamma (NY (y - a))))
    (hom_comp (inner_norm_gradient hY (y - a)) (hsys_identity_hom - 0)) =
  hsys_radial_differential y by exact: hc3.
apply: hom_ext => w; rewrite !hom_compE hom_scaleE.
change ((NY (y - a))^-1 * dotY (y - a) (w - 0) * dgamma (NY (y - a)) =
  dgamma (NY (y - a)) * ((NY (y - a))^-1 * dotY (y - a) w)).
by rewrite subr0 mulrC.
Qed.

(** Source for [hsys_radial_class_one_field]: φ is of class 1 with the
    differential field Dφ = [hsys_radial_differential] (Federer 3.1.1,
    p. 210), from class ∞ and uniqueness of differentials (Federer
    3.1.1, p. 209). Used for the product rule D(φ g) = φ Dg + Dφ · g of
    2.1 in 4.6. *)
Lemma hsys_radial_class_one_field :
  is_norm_class_one_field NY NS setT hsys_radial hsys_radial_differential.
Proof.
have [D0 hD0] := (norm_class_firstP hNY GS setT hsys_radial).1
  (hsys_radial_all_orders 1).
suff -> : hsys_radial_differential = D0 by [].
apply: funext => y; apply: (norm_differential_unique hNY GS
  (hsys_radial_differentialP y)).
exact: (norm_class_one_differential hD0).
Qed.

(** Source for [hsys_radial_gradient_pairing]: Dφ(y)(w) = w • grad φ(y),
    the defining equation of the gradient in Federer 3.1.1, p. 209
    ([is_differential_gradient]). *)
Lemma hsys_radial_gradient_pairing (y : Y) :
  is_differential_gradient dotY (hsys_radial_differential y)
    (hsys_radial_gradient y).
Proof.
move=> w; rewrite hom_scaleE /hsys_radial_gradient.
rewrite (bilZr (inner_bilinear hY)) (inner_symmetric hY w (y - a)).
change (dgamma (NY (y - a)) * ((NY (y - a))^-1 * dotY (y - a) w) =
  dgamma (NY (y - a)) / NY (y - a) * dotY (y - a) w).
by rewrite mulrA.
Qed.

(** Source for [hsys_radial_gradient_norm]: |grad φ(y)| = |γ'(|y - a|)|
    for y ≠ a, and grad φ(a) = 0. *)
Lemma hsys_radial_gradient_norm (y : Y) :
  NY (hsys_radial_gradient y) =
    if y == a then 0 else `|dgamma (NY (y - a))|.
Proof.
rewrite /hsys_radial_gradient inner_normZ.
have [->|hya] := eqVneq y a; first by rewrite subrr inner_norm0 mulr0.
have hp : 0 < NY (y - a) by rewrite inner_norm_gt0 subr_eq0.
by rewrite normrM normfV (gtr0_norm hp) mulfVK ?gt_eqF.
Qed.

(** Source for [hsys_radial_differential_norm]: |Dφ(y)(w)| <=
    |grad φ(y)| |w| (Cauchy–Schwarz, Federer 1.7.1). *)
Lemma hsys_radial_differential_le (y w : Y) :
  `|hsys_radial_differential y w| <= NY (hsys_radial_gradient y) * NY w.
Proof.
rewrite (hsys_radial_gradient_pairing y w) (inner_symmetric hY).
exact: inner_cauchy.
Qed.

End RadialProfile.

Section CutoffAllOrders.
Variable R : realType.
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [hsys_cutoff_all_orders]: Kolasiński (2026), proof of 4.6:
    the function γ of [hsys_cutoff_class_infinity] (class ∞ in the sense
    of Federer 3.1.11, p. 220, in the operator spaces of
    [ContinuousMultilinear]), stated with [norm_class_all_orders]. *)
Lemma hsys_cutoff_all_orders (t s : R) : t < s ->
  exists gamma dgamma : R -> R,
  [/\ norm_class_all_orders GS GS (fun _ => True) (gamma : R^o -> R^o),
    forall x, has_real_curve_derivative gamma x (dgamma x),
    forall x, 0 <= gamma x <= 1,
    (forall x, x <= t -> gamma x = 1) /\
      (forall x, t + 3 * (s - t) / 4 <= x -> gamma x = 0) &
    forall x, 0 <= - dgamma x <= 2 * (s - t)^-1].
Proof.
move=> hts.
have [g [dg [hg hd hb hlr hs]]] := @hsys_cutoff_class_infinity R
  (fun j => @ContinuousMultilinear.space R j R^o R^o NS NS GS GS)
  (fun j => @ContinuousMultilinear.evaluation R j R^o R^o NS NS GS GS)
  (fun j => @ContinuousMultilinear.norm R j R^o R^o NS NS GS GS)
  (fun j => @ContinuousMultilinear.laws R j R^o R^o NS NS GS GS) t s hts.
by exists g, dg; split.
Qed.

End CutoffAllOrders.

Section LowerMassCutoff.
Variables (R : realType) (d : nat).
Local Notation Y := (R_n R d).
Local Notation hY := (@euclidean_inner_productP R d).
Local Notation NY := (inner_norm hY).
Local Notation hNY := (inner_norm_real_norm hY).
Local Notation dotY := (@euclidean_inner_product R d).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NTY := (real_norm_metric_space hNY).

(** Source for [hsys_4_6_cutoff]: Kolasiński (2026), proof of 4.6, lines
    1027–1036: for 0 < t < s and a ∈ R^{n+1} (here R^d) the function
    φ(y) = γ(|y - a|), with γ as chosen in the text ([hsys_cutoff]), is
    of class ∞ (Federer 3.1.11, p. 220), 0 <= φ <= 1,
    spt φ ⊆ U(a, s) (spt φ = Clos {y : φ(y) ≠ 0}, Federer 2.5.13,
    p. 106), spt φ is compact, φ(y) = 1 for |y - a| <= t, and 4.6(grad):
    |grad φ(y)| <= 2 (s - t)^{-1} and grad φ(y) = 0 unless
    t < |y - a| < s. The differential field Dφ of class 1 and the
    gradient of Federer 3.1.1, p. 209 (Dφ(y)(w) = w • grad φ(y)) are
    given explicitly. *)
Theorem hsys_4_6_cutoff (t s : R) (a : Y) : 0 < t -> t < s ->
  exists (phi : Y -> R) (Dphi : Y -> Hom Y R^o) (gphi : Y -> Y),
  [/\ norm_class_all_orders hNY GS setT (phi : Y -> R^o),
    is_norm_class_one_field NY NS setT phi Dphi,
    forall y, is_differential_gradient dotY (Dphi y) (gphi y),
    forall y, 0 <= phi y <= 1 &
    [/\ closure [set y : NTY | phi y <> 0] `<=` [set y | NY (y - a) < s],
      compact (closure [set y : NTY | phi y <> 0]),
      forall y, NY (y - a) <= t -> phi y = 1,
      forall y, NY (gphi y) <= 2 * (s - t)^-1 &
      forall y, ~ (t < NY (y - a) < s) -> gphi y = 0]].
Proof.
move=> ht hts.
have [g [dg [hgs hgd hgb [hgl hgr] hgs']]] := hsys_cutoff_all_orders hts.
pose r0 := t + 3 * (s - t) / 4.
have hr0 : r0 < s by rewrite /r0; lra.
exists (hsys_radial g a), (hsys_radial_differential dg a),
  (hsys_radial_gradient dg a); split.
- exact: hsys_radial_all_orders ht hgs hgl.
- exact: hsys_radial_class_one_field ht hgs hgd hgl.
- exact: hsys_radial_gradient_pairing.
- by move=> y; exact: hgb.
have hsub : [set y : NTY | hsys_radial g a y <> 0] `<=`
    metric_closed_ball (a : NTY) r0.
  move=> y hy; rewrite /metric_closed_ball /= real_norm_metric_distanceE.
  rewrite -opprB inner_normN leNgt; apply/negP => hlt; apply: hy.
  exact: hgr (ltW hlt).
have hcl : closure [set y : NTY | hsys_radial g a y <> 0] `<=`
    metric_closed_ball (a : NTY) r0.
  move=> y hy; have := closureS hsub hy.
  by rewrite -(proj1 (closure_id _) (@metric_closed_ball_closed R NTY a r0)).
split.
- move=> y /hcl; rewrite /metric_closed_ball /= real_norm_metric_distanceE.
  by rewrite -opprB inner_normN => hy; exact: le_lt_trans hy hr0.
- apply: (subclosed_compact _ (@hsys_ball_compact R d (NY a + r0))).
    exact: closed_closure.
  move=> y /hcl; rewrite /metric_closed_ball /= real_norm_metric_distanceE.
  rewrite -opprB inner_normN => hy.
  have -> : y = (y - a) + a by rewrite subrK.
  by apply: le_trans (inner_norm_triangle hY _ _) _; lra.
- by move=> y hy; exact: hgl.
- move=> y; rewrite hsys_radial_gradient_norm.
  have h2 : 0 <= 2 * (s - t)^-1.
    by rewrite mulr_ge0 // invr_ge0 subr_ge0 ltW.
  case: eqP => // _.
  have /andP[h1 h3] := hgs' (NY (y - a)).
  by rewrite ler0_norm // -oppr_ge0.
- move=> y hy.
  have hdg : dg (NY (y - a)) = 0.
    have [hle|hgt] := leP (NY (y - a)) t.
      apply: (hsys_derivative_max_zero (hgd _)) => x.
      by rewrite (hgl _ hle); case/andP: (hgb x).
    have hs : s <= NY (y - a).
      by rewrite leNgt; apply/negP => hlt; apply: hy; rewrite hgt hlt.
    apply: (hsys_derivative_min_zero (hgd _)) => x.
    by rewrite (hgr (NY (y - a))); [case/andP: (hgb x) | lra].
  by rewrite /hsys_radial_gradient hdg mul0r scale0r.
Qed.

End LowerMassCutoff.
