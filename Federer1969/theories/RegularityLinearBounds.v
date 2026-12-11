(** Federer (1969), 5.2.15, p. 558: the uniform bounds for the data of
    the difference quotients of a linear system. With h = t e_i and the
    maps zeta_t, eta_t of RegularityLinearQuotient.v, suppose on U(b, rho)

      |D_i Omega| <= o1,          h_delta(D_i Omega) <= o2,
      ||D_i A|| <= a1,            h_delta(D_i A) <= a2,
      ||D g|| <= g0,              h_delta(D g) <= g1,

    where D_i A(x) is the form with <tau (.) sigma, D_i A(x)> equal to
    the partial derivative of y |-> <tau (.) sigma, A(y)> at x. Then
    for the points x, y whose segments to x + h, y + h lie in U(b, rho),

      |g_t(x)| <= g0,
      |zeta_t(x)| <= o1,          |zeta_t(x) - zeta_t(y)| <= o2 |x - y|^delta,
      |eta_t(x)| <= a1 g0,
      |eta_t(x) - eta_t(y)| <= (a2 g0 + a1 g1) |x - y|^delta.

    These are the bounds of Federer p. 558 (and of the inequalities
    eq:tower:nu-bounds of the draft MK2) in the form required by the
    basic estimate 5.2.3 and by 5.2.14. All follow from the mean value
    inequality 3.1.1, p. 211, along the segment from x to x + h, and
    from the representation of a linear functional on
    Hom(R^m, R^(n-m)) through the inner product, 1.7.9, p. 35. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom Bilinear TensorUP RealNormUP NormMetric
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities
  InnerMetric InnerConvex
  HilbertFormCompactness GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts NormDifferentialUP
  NormDifferentialLocal NormDifferentialArithmetic NormDifferentialAffineLine
  NormDifferentialConvexBound NormHigherCurveDerivativeUP NormClassOneUP
  NormRegularity CoveringFamilyUP SymmetricForms SymmetricOperatorNorm
  SymmetricOperatorNormUP EllipticSystemForms EllipticInwardBalls
  CurrentMapDifferential RealPower HolderConstant FrozenSystemStatements
  RegularityStatement DifferenceQuotientBasics RegularitySetup
  RegularityQ2Data RegularityOmega CoordinateProjection
  RegularityLinearQuotient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularityLinearSegment.
Variables (R : realType) (X Z : lmodType R) (NX : X -> R) (NZ : Z -> R).
Hypotheses (hNX : is_real_norm NX) (hNZ : is_real_norm NZ).
Local Notation GS := (@scalar_absolute_value_norm R).

(** Source for [regularity_linear_segment_bound]: the mean value
    inequality of Federer 3.1.1, p. 211, along the segment from x to
    x + v: |F(x + v) - F(x)| <= M whenever |DF(x + s v)(v)| <= M for
    0 <= s <= 1. *)
Lemma regularity_linear_segment_bound (O : set X) (F : X -> Z)
    (L : X -> Hom X Z) (x v : X) (M : R) :
  0 <= M ->
  (forall s, 0 <= s <= 1 ->
    has_norm_differential NX NZ O F (x + s *: v) (L (x + s *: v)) /\
    NZ (L (x + s *: v) v) <= M) ->
  NZ (F (x + v) - F x) <= M.
Proof.
move=> hM hL.
pose S := [set s : R^o | 0 <= s <= 1].
have hS : is_inner_convex S.
  move=> a c; rewrite /S /= => /andP [ha0 ha1] /andP [hc0 hc1] l hl0 hl1.
  by rewrite /GRing.scale /=; apply/andP; split; nra.
have hD a : S a -> exists L' : Hom R^o Z,
    has_norm_differential (fun s : R^o => `|s|) NZ
      (fun s => O (x + s *: v)) (fun s => F (x + s *: v)) a L' /\
    forall r, NZ (L' r) <= M * `|r|.
  move=> ha; have [hd hb] := hL a ha.
  exists (hom_comp (L (x + a *: v)) (scalar_coefficient_linear_map v)).
  split; first exact: (norm_differential_along_affine_line hNX hNZ hd).
  move=> r; rewrite hom_compE.
  change (NZ (L (x + a *: v) (r *: v)) <= M * `|r|).
  rewrite linearZ (real_seminorm_scale hNZ.1) mulrC.
  by apply: ler_wpM2r=> //; exact: normr_ge0.
have h1 : S 1 by rewrite /S /= ler01 lexx.
have h0 : S 0 by rewrite /S /= lexx ler01.
have hb := norm_differential_convex_bound GS hNZ hS hM hD h1 h0.
move: hb; rewrite scale1r scale0r addr0 subr0 normr1 mulr1.
by [].
Qed.
End RegularityLinearSegment.

(** Source for [regularity_linear_regroup]: the regrouping
    (a - b) - (c - d) = (a - c) - (b - d) in the Hölder bounds of
    Federer 5.2.15, p. 558. *)
Lemma regularity_linear_regroup (G : zmodType) (a b c d : G) :
  (a - b) - (c - d) = (a - c) - (b - d).
Proof.
rewrite !opprB [LHS]addrACA [RHS]addrACA; congr (_ + _).
exact: addrC.
Qed.

Section RegularityLinearBounds.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun t : R^o => `|t|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation D := (@current_map_differential R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation efv := (@elliptic_form_value R H).
Local Notation Bo := (@metric_open_ball R T).

Variables (A dA : X -> S_m H R^o 2) (Om dOm : X -> H) (g : X -> Y)
  (i : 'I_m) (b : T) (rho t delta a1 a2 o1 o2 g0 g1 : R).

Local Notation W1 := (Bo b rho).
Local Notation h := (t *: e i).
Local Notation zeta := (regularity_linear_zeta Om i t).
Local Notation eta := (regularity_linear_eta A W1 g i t).
Local Notation Dg := (D W1 g).

Hypothesis hAd : forall tau sigma : H, exists L : X -> Hom X R^o,
  is_norm_class_one_field NX NS W1 (fun y => (efv (A y) tau sigma : R^o)) L
  /\ forall x, W1 x -> L x (e i) = efv (dA x) tau sigma.
Hypothesis ha1 : 0 <= a1.
Hypothesis hdA1 : forall x, W1 x ->
  (symmetric_operator_norm GH.1 NS (dA x) <= a1%:E)%E.
Hypothesis hdA2 : elliptic_coefficient_holder_bound W1 dA delta a2.
Hypothesis hOd : exists L : X -> Hom X H,
  is_norm_class_one_field NX NH W1 Om L /\
  forall x, W1 x -> L x (e i) = dOm x.
Hypothesis ho1 : 0 <= o1.
Hypothesis hdO1 : forall x, W1 x -> NH (dOm x) <= o1.
Hypothesis hdO2 : is_holder_bound W1 (dOm : T -> TH) delta o2.
Hypothesis hg : norm_class GX GY W1 g 1%N.
Hypothesis hg0 : 0 <= g0.
Hypothesis hgb : forall x, W1 x -> NH (Dg x) <= g0.
Hypothesis hg1 : is_holder_bound W1 (Dg : T -> TH) delta g1.
Hypothesis ht : 0 < t.

Local Notation seg x := (forall s, 0 <= s <= 1 -> W1 (x + s *: h)).

Let basis_norm : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01); rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

Let h_norm : NX h = t.
Proof. by rewrite (real_seminorm_scale GX.1) basis_norm mulr1 gtr0_norm. Qed.

Let seg0 x : seg x -> W1 x.
Proof. by move=> hs; have := hs 0; rewrite scale0r addr0; apply; lra. Qed.

Let seg1 x : seg x -> W1 (x + h).
Proof. by move=> hs; have := hs 1; rewrite scale1r; apply; lra. Qed.

Let hti : 0 <= t^-1.
Proof. by rewrite invr_ge0 ltW. Qed.

Let tK (c : R) : t^-1 * (t * c) = c.
Proof. by rewrite mulrA mulVf ?mul1r //; exact: lt0r_neq0. Qed.

Let dual_bound (Z : H) (C : R) :
  0 <= C -> (forall s : H, `|Q Z s| <= C * NH s) -> NH Z <= C.
Proof.
move=> hC hb.
have h0 := inner_norm_nonnegative hH Z.
have hsq : NH Z * NH Z <= C * NH Z.
  by rewrite -expr2 inner_norm_sqr; exact: le_trans (ler_norm _) (hb Z).
have [->|hne] := eqVneq (NH Z) 0; first by [].
have hp : 0 < NH Z by rewrite lt_def hne h0.
by rewrite -(ler_pM2r hp).
Qed.

Let pair_interior (v a : X) : W1 a -> W1 (a + v) ->
  norm_domain_interior NX [set z | W1 z /\ W1 (z + v)] a.
Proof.
rewrite !regularity_open_ball_norm /= => ha hav.
exists (Num.min (rho - NX (a - b)) (rho - NX (a + v - b))); split.
  by rewrite lt_min !subr_gt0 ha hav.
move=> w; rewrite lt_min=> /andP [h1 h2].
rewrite /=.
have hT1 := inner_norm_triangle hX (a - b) w.
have hT2 := inner_norm_triangle hX (a + v - b) w.
have e1 : a + w - b = a - b + w by rewrite addrAC.
have e2 : a + w + v - b = a + v - b + w.
  by rewrite -!addrA [w + (v - b)]addrCA [w - b]addrC.
by rewrite e1 e2; split; lra.
Qed.

Let pair_point x y s : seg x -> seg y -> 0 <= s <= 1 ->
  x + s *: h + (y - x) = y + s *: h.
Proof. by move=> _ _ _; rewrite addrAC addrCA subrr addr0. Qed.

(** Source for [regularity_linear_quotient_bound]: Federer 5.2.15,
    p. 558, |g_nu(x)| <= |D g|, by the mean value inequality of 3.1.1,
    p. 211. *)
Lemma regularity_linear_quotient_bound x : seg x ->
  NY (difference_quotient g i t x) <= g0.
Proof.
move=> hs.
have hF := current_map_differential_class_one_field hg.
have hb : NY (g (x + h) - g x) <= t * g0.
  apply: (regularity_linear_segment_bound GX GY (L := Dg)).
    by apply: mulr_ge0=> //; exact: ltW ht.
  move=> s hs01; split.
    exact: norm_class_one_differential hF _ (hs s hs01).
  apply: le_trans (hilbert_hom_apply_bound _ _) _.
  rewrite h_norm [_ * t]mulrC; apply: ler_wpM2l; first exact: ltW ht.
  exact: hgb (hs s hs01).
rewrite /difference_quotient (real_seminorm_scale GY.1) ger0_norm //.
by rewrite -(tK g0); apply: ler_wpM2l.
Qed.

(** Source for [regularity_linear_zeta_bound]: Federer 5.2.15, p. 558,
    |zeta_nu(x)| <= |D_i Omega_s|. *)
Lemma regularity_linear_zeta_bound x : seg x -> NH (zeta x) <= o1.
Proof.
move=> hs; have [LO [hLO hLOi]] := hOd.
have hb : NH (Om (x + h) - Om x) <= t * o1.
  apply: (regularity_linear_segment_bound GX GH (L := LO)).
    by apply: mulr_ge0=> //; exact: ltW ht.
  move=> s hs01; split.
    exact: norm_class_one_differential hLO _ (hs s hs01).
  rewrite (linZ (hom_linear _)) (real_seminorm_scale GH.1) gtr0_norm //.
  rewrite hLOi; last exact: hs.
  by apply: ler_wpM2l; [exact: ltW ht|exact: hdO1 (hs s hs01)].
rewrite /regularity_linear_zeta (real_seminorm_scale GH.1) ger0_norm //.
by rewrite -(tK o1); apply: ler_wpM2l.
Qed.

(** Source for [regularity_linear_zeta_holder]: Federer 5.2.15, p. 558,
    h_delta(zeta_nu) <= h_delta(D_i Omega_s), by 3.1.1, p. 211, applied
    to z |-> Omega(z) - Omega(z + y - x) along the segment from x to
    x + h. *)
Lemma regularity_linear_zeta_holder x y : seg x -> seg y ->
  NH (zeta x - zeta y) <= o2 * real_power (NX (x - y)) delta.
Proof.
move=> hsx hsy; have [LO [hLO hLOi]] := hOd.
have [ho20 hho] := hdO2.
set w := y - x.
set p := real_power (NX (x - y)) delta.
have hp : 0 <= p := real_power_nonnegative _ _.
pose B := [set z | W1 z /\ W1 (z + w)].
pose F := fun z => Om z + (-1) *: Om (z + w).
have hb : NH (F (x + h) - F x) <= t * (o2 * p).
  apply: (regularity_linear_segment_bound GX GH (O := B) (F := F)
    (L := fun z => LO z + (-1) *: LO (z + w))).
    by apply: mulr_ge0; [exact: ltW ht|exact: mulr_ge0].
  move=> s hs01.
  have hz := hsx s hs01; have hzw := hsy s hs01.
  rewrite -(pair_point hsx hsy hs01) in hzw.
  have hBi := pair_interior hz hzw.
  split.
    have h1 := norm_differential_restrict (fun z (hz : B z) => hz.1) hBi
      (norm_class_one_differential hLO hz).
    have h2 := difference_quotient_shift_differential hBi
      (fun z (hz : B z) => hz.2) (norm_class_one_differential hLO hzw).
    exact: (norm_differential_add GH h1 (norm_differential_scale GX GH (-1)
      h2)).
  rewrite hom_addE hom_scaleE scaleN1r !(linZ (hom_linear _)) -scalerBr.
  rewrite (real_seminorm_scale GH.1) gtr0_norm // !hLOi //.
  apply: ler_wpM2l; first exact: ltW ht.
  have hd := hho _ _ hz hzw; rewrite !inner_metric_distanceE in hd.
  apply: le_trans hd _; apply: ler_wpM2l=> //.
  have -> : x + s *: h - (x + s *: h + (y - x)) = x - y.
    by rewrite opprD addrA subrr add0r opprB.
  by [].
have hE : zeta x - zeta y = t^-1 *: (F (x + h) - F x).
  have e1 : x + h + w = y + h by rewrite /w addrAC addrCA subrr addr0 addrC.
  have e2 : x + w = y by rewrite /w addrC subrK.
  rewrite /regularity_linear_zeta /F e1 e2 !scaleN1r -scalerBr.
  by congr (_ *: _); rewrite regularity_linear_regroup.
rewrite hE (real_seminorm_scale GH.1) ger0_norm //.
by rewrite -(tK (o2 * p)); apply: ler_wpM2l.
Qed.

Let Q_subl (u v w : H) : Q (u - v) w = Q u w - Q v w.
Proof.
rewrite (bilDl (inner_bilinear hH)) -[- v]scaleN1r.
rewrite (bilZl (inner_bilinear hH)).
by rewrite /GRing.scale /= mulN1r.
Qed.

Let efv_subl (B : S_m H R^o 2) (u v w : H) :
  efv B (u - v) w = efv B u w - efv B v w.
Proof.
have hl : linear (fun z => (efv B z w : R^o)).
  exact: (elliptic_form_symmetric_bilinear B).1.1 w.
rewrite -[- v]scaleN1r (linD hl) (linZ hl).
by rewrite /GRing.scale /= mulN1r.
Qed.

(** The mean value inequality for the coefficient maps of A. *)
Let coefficient_bound (tau sigma : H) z (M : R) : 0 <= M ->
  (forall s, 0 <= s <= 1 -> W1 (z + s *: h)) ->
  (forall s, 0 <= s <= 1 ->
    `|efv (dA (z + s *: h)) tau sigma| <= M) ->
  `|efv (A (z + h)) tau sigma - efv (A z) tau sigma| <= t * M.
Proof.
move=> hM hs hb; have [L [hL hLi]] := hAd tau sigma.
apply: (regularity_linear_segment_bound GX GS
  (F := fun y => (efv (A y) tau sigma : R^o)) (L := L)).
  by apply: mulr_ge0=> //; exact: ltW ht.
move=> s hs01; split.
  exact: norm_class_one_differential hL _ (hs s hs01).
rewrite (linZ (hom_linear _)) hLi; last exact: hs.
rewrite (real_seminorm_scale GS.1) gtr0_norm //.
by apply: ler_wpM2l; [exact: ltW ht|exact: hb].
Qed.

(** Source for [regularity_linear_eta_bound]: Federer 5.2.15, p. 558,
    |eta_nu(x)| <= ||D_i A|| |D g|. *)
Lemma regularity_linear_eta_bound x : seg x -> NH (eta x) <= a1 * g0.
Proof.
move=> hs; apply: dual_bound; first exact: mulr_ge0.
move=> sigma; rewrite regularity_linear_etaE.
set tau := Dg (x + h).
have htau : NH tau <= g0 by apply: hgb; exact: seg1.
have hn := inner_norm_nonnegative hH sigma.
have hb := coefficient_bound (tau := tau) (sigma := sigma)
  (M := a1 * NH tau * NH sigma)
  (mulr_ge0 (mulr_ge0 ha1 (inner_norm_nonnegative _ _)) hn) hs
  (fun s hs01 => elliptic_form_value_bound (hdA1 (hs s hs01)) tau sigma).
rewrite normrM ger0_norm //.
apply: le_trans (ler_wpM2l hti hb) _.
rewrite tK; apply: ler_wpM2r=> //.
by apply: ler_wpM2l.
Qed.

(** Source for [regularity_linear_eta_holder]: Federer 5.2.15, p. 558,
    h_delta(eta_nu) <= h_delta(D_i A) |D g| + ||D_i A|| h_delta(D g),
    by 3.1.1, p. 211, applied to z |-> <tau (.) sigma, A(z) - A(z + y
    - x)> along the segment from x to x + h. *)
Lemma regularity_linear_eta_holder x y : seg x -> seg y ->
  NH (eta x - eta y) <=
    (a2 * g0 + a1 * g1) * real_power (NX (x - y)) delta.
Proof.
move=> hsx hsy.
have [ha20 hha] := hdA2.
have [hg10 hhg] := hg1.
set w := y - x.
set p := real_power (NX (x - y)) delta.
have hp : 0 <= p := real_power_nonnegative _ _.
apply: dual_bound.
  by apply: mulr_ge0=> //; apply: addr_ge0; apply: mulr_ge0.
move=> sigma; rewrite Q_subl !regularity_linear_etaE.
set tx := Dg (x + h); set ty := Dg (y + h).
have hn := inner_norm_nonnegative hH sigma.
have htx : NH tx <= g0 by apply: hgb; exact: seg1.
have htxy : NH (tx - ty) <= g1 * p.
  have hd := hhg _ _ (seg1 hsx) (seg1 hsy).
  rewrite !inner_metric_distanceE in hd.
  have e0 : x + h - (y + h) = x - y.
    by rewrite opprD addrACA subrr addr0.
  by rewrite e0 in hd; exact: hd.
(* The term with A(z) - A(z + w). *)
have [L [hL hLi]] := hAd tx sigma.
pose B := [set z | W1 z /\ W1 (z + w)].
pose F := fun z => (efv (A z) tx sigma : R^o) +
  (-1) *: (efv (A (z + w)) tx sigma : R^o).
have hF : `|F (x + h) - F x| <= t * (a2 * p * NH tx * NH sigma).
  apply: (regularity_linear_segment_bound GX GS (O := B) (F := F)
    (L := fun z => L z + (-1) *: L (z + w))).
    apply: mulr_ge0; first exact: ltW ht.
    by apply: mulr_ge0=> //; apply: mulr_ge0; [exact: mulr_ge0|
      exact: inner_norm_nonnegative].
  move=> s hs01.
  have hz := hsx s hs01; have hzw := hsy s hs01.
  rewrite -(pair_point hsx hsy hs01) in hzw.
  have hBi := pair_interior hz hzw.
  split.
    have h1 := norm_differential_restrict (fun z (hz : B z) => hz.1) hBi
      (norm_class_one_differential hL hz).
    have h2 := difference_quotient_shift_differential hBi
      (fun z (hz : B z) => hz.2) (norm_class_one_differential hL hzw).
    exact: (norm_differential_add GS h1 (norm_differential_scale GX GS (-1)
      h2)).
  rewrite hom_addE hom_scaleE scaleN1r !(linZ (hom_linear _)) -scalerBr.
  rewrite (real_seminorm_scale GS.1) gtr0_norm // !hLi //.
  apply: ler_wpM2l; first exact: ltW ht.
  have -> : efv (dA (x + s *: h)) tx sigma -
      efv (dA (x + s *: h + w)) tx sigma =
      efv (dA (x + s *: h) - dA (x + s *: h + w)) tx sigma by [].
  have hd := hha _ _ hz hzw; rewrite !inner_metric_distanceE in hd.
  have e0 : x + s *: h - (x + s *: h + w) = x - y.
    by rewrite opprD addrA subrr add0r opprB.
  rewrite e0 in hd.
  exact: elliptic_form_value_bound hd tx sigma.
(* The term with tau_x - tau_y. *)
have hG : `|efv (A (y + h)) (tx - ty) sigma - efv (A y) (tx - ty) sigma|
    <= t * (a1 * NH (tx - ty) * NH sigma).
  apply: (coefficient_bound _ hsy).
    by apply: mulr_ge0=> //; apply: mulr_ge0=> //;
      exact: inner_norm_nonnegative.
  move=> s hs01; exact: elliptic_form_value_bound (hdA1 (hsy s hs01)) _ _.
have e1 : x + h + w = y + h by rewrite /w addrAC addrCA subrr addr0 addrC.
have e2 : x + w = y by rewrite /w addrC subrK.
have hE : t^-1 * (efv (A (x + h)) tx sigma - efv (A x) tx sigma) -
    t^-1 * (efv (A (y + h)) ty sigma - efv (A y) ty sigma) =
    t^-1 * ((F (x + h) - F x) +
      (efv (A (y + h)) (tx - ty) sigma - efv (A y) (tx - ty) sigma)).
  rewrite /F e1 e2 !efv_subl /GRing.scale /=.
  by ring.
rewrite hE normrM ger0_norm //.
have hsum := ler_normD (F (x + h) - F x)
  (efv (A (y + h)) (tx - ty) sigma - efv (A y) (tx - ty) sigma).
have hb : `|F (x + h) - F x +
    (efv (A (y + h)) (tx - ty) sigma - efv (A y) (tx - ty) sigma)| <=
    t * ((a2 * g0 + a1 * g1) * p * NH sigma).
  apply: le_trans hsum _.
  have h1 : t * (a2 * p * NH tx * NH sigma) <= t * (a2 * p * g0 * NH sigma).
    apply: ler_wpM2l; first exact: ltW ht.
    apply: ler_wpM2r=> //; apply: ler_wpM2l=> //; exact: mulr_ge0.
  have h2 : t * (a1 * NH (tx - ty) * NH sigma) <=
      t * (a1 * (g1 * p) * NH sigma).
    apply: ler_wpM2l; first exact: ltW ht.
    by apply: ler_wpM2r=> //; apply: ler_wpM2l.
  have -> : t * ((a2 * g0 + a1 * g1) * p * NH sigma) =
      t * (a2 * p * g0 * NH sigma) + t * (a1 * (g1 * p) * NH sigma).
    by ring.
  by apply: lerD; [exact: le_trans hF h1|exact: le_trans hG h2].
apply: le_trans (ler_wpM2l hti hb) _.
by rewrite tK.
Qed.
End RegularityLinearBounds.
