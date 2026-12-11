(** Federer (1969), 5.2.15, pp. 555–557: the difference quotients
    f_nu(x) = nu [f(x + nu^-1 e_i) - f(x)] of the proof, written
    u_t(x) = t^-1 (u(x + t e_i) - u(x)) with t = nu^-1. For a map u of
    class 1 on U(b, rho) and 0 < t <= d < rho, the map u_t is of class 1
    on U(b, rho - d) with D u_t(x) = t^-1 (Du(x + t e_i) - Du(x)); if
    Du satisfies a Hölder condition with constant h on U(b, rho), then
    h_delta(D u_t) <= 2 h / t, and |u_t(x) - D_i u(x)| <= h t^delta by
    the mean value inequality of 3.1.1, p. 211, so that u_t converges
    to D_i u uniformly on U(b, rho - d). The first part is proved for
    maps between arbitrary normed spaces. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanHomOperator EuclideanHomCompositionBound HomSpaceTopology
  InnerProductUP InnerNorm InnerMetric HilbertFormCompactness InnerConvex
  NormDifferentialUP NormDifferentialLocal NormDifferentialLinear
  NormDifferentialArithmetic NormDifferentialConvexBound NormClassOneUP
  NormRegularity CurrentMapDifferential CoveringFamilyUP EllipticInwardBalls
  RealPower HolderConstant CoordinateProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [difference_quotient_subrACA]: the regrouping
    nu [Df(x + h) - Df(y + h)] - nu [Df(x) - Df(y)] in the Hölder
    bound of Federer 5.2.15, p. 556. *)
Local Lemma difference_quotient_subrACA (G : zmodType) (p s q r : G) :
  (p - s) - (q - r) = (p - q) - (s - r).
Proof. by rewrite !opprB !addrA -!(addrAC _ r) addrAC. Qed.

(** Source for [difference_quotient_regroup]: the regrouping
    f(x + h) - (L x + t L(e_i)) - (f(x) - L x) of the mean value
    estimate in Federer 5.2.15, p. 557. *)
Local Lemma difference_quotient_regroup (G : zmodType) (p a c q : G) :
  p - (a + c) - (q - a) = (p - q) - c.
Proof.
rewrite opprB opprD !addrA (addrAC (p - a)) addrNK.
by rewrite addrAC.
Qed.

Section DifferenceQuotientGeneric.
Variable R : realType.
Variables X W : lmodType R.
Variables (NX : X -> R) (NW : W -> R).
Hypotheses (hNX : is_real_norm NX) (hNW : is_real_norm NW).

(** Source for [difference_quotient_dir]: the difference quotient
    t^-1 (u(x + t v) - u(x)) of Federer 5.2.15, p. 555, in an
    arbitrary direction v. *)
Definition difference_quotient_dir (u : X -> W) (v : X) (t : R) : X -> W :=
  fun x => t^-1 *: (u (x + t *: v) - u x).

Let hom_subE (L M : Hom X W) x : (L - M) x = L x - M x.
Proof.
have h : (L - M) x + M x = L x by rewrite -hom_addE subrK.
by rewrite -h addrK.
Qed.

(** Source for [difference_quotient_shift_differential]: the chain rule of
    3.1.1, p. 210, for the translation x |-> x + v, used for the
    difference quotients in Federer 5.2.15, p. 555. *)
Lemma difference_quotient_shift_differential (A B : X -> Prop) (u : X -> W)
    (v a : X) (L : Hom X W) :
  norm_domain_interior NX B a -> (forall y, B y -> A (y + v)) ->
  has_norm_differential NX NW A u (a + v) L ->
  has_norm_differential NX NW B (fun x => u (x + v)) a L.
Proof.
move=> hB hBA hL; split=> //; first exact: norm_differential_bounded hL.
move=> e he; have [d [hd hrem]] := norm_differential_remainder hL he.
exists d; split=> // h hh hs.
have heq : a + h + v = a + v + h by rewrite addrAC.
rewrite heq; apply: hrem hs.
by rewrite -heq; exact: hBA.
Qed.

(** Source for [difference_quotient_dir_differential]: the
    differential of u_t in Federer 5.2.15, p. 556,
    D u_t(a) = t^-1 (Du(a + t v) - Du(a)). *)
Lemma difference_quotient_dir_differential (A B : X -> Prop) (u : X -> W)
    (v a : X) (t : R) (La Lb : Hom X W) :
  norm_domain_interior NX B a -> (forall y, B y -> A y) ->
  (forall y, B y -> A (y + t *: v)) ->
  has_norm_differential NX NW A u (a + t *: v) La ->
  has_norm_differential NX NW A u a Lb ->
  has_norm_differential NX NW B (difference_quotient_dir u v t) a
    (t^-1 *: (La - Lb)).
Proof.
move=> hB hBA hBv hLa hLb.
have h1 := difference_quotient_shift_differential hB hBv hLa.
have h2 := norm_differential_restrict hBA hB hLb.
have h3 := norm_differential_scale hNX hNW (-1) h2.
have h4 := norm_differential_add hNW h1 h3.
have h5 := norm_differential_scale hNX hNW t^-1 h4.
have hE : t^-1 *: (La + (-1) *: Lb) = t^-1 *: (La - Lb) by rewrite scaleN1r.
rewrite hE in h5.
apply: (norm_differential_domain_agreement hNX _ h5)=> x _.
by rewrite /difference_quotient_dir scaleN1r.
Qed.

(** Source for [difference_quotient_dir_class_one]: Federer 5.2.15,
    p. 556, "f_nu is of class 1", with the explicit field
    x |-> t^-1 (Du(x + t v) - Du(x)). *)
Lemma difference_quotient_dir_class_one (A B : X -> Prop) (u : X -> W)
    (v : X) (t : R) (Du : X -> Hom X W) :
  is_norm_class_one_field NX NW A u Du ->
  (forall y, B y -> norm_domain_interior NX B y) ->
  (forall y, B y -> A y) -> (forall y, B y -> A (y + t *: v)) ->
  is_norm_class_one_field NX NW B (difference_quotient_dir u v t)
    (fun x => t^-1 *: (Du (x + t *: v) - Du x)).
Proof.
move=> hu hBi hBA hBv.
have hD a : B a -> has_norm_differential NX NW B
    (difference_quotient_dir u v t) a (t^-1 *: (Du (a + t *: v) - Du a)).
  move=> ha.
  apply: (difference_quotient_dir_differential (hBi a ha) hBA hBv _ _).
  - exact: norm_class_one_differential hu _ (hBv a ha).
  - exact: norm_class_one_differential hu _ (hBA a ha).
split.
- move=> a ha; split; first exact: hBi.
  exact: (norm_differential_continuous_at hNW (hD a ha)).
- exact: hD.
- move=> a ha e he.
  have hc := norm_class_one_continuity hu.
  pose c := `|t^-1|.
  have hc0 : 0 <= c := normr_ge0 _.
  pose e' := e / (2 * (c + 1)).
  have he' : 0 < e' by rewrite /e' divr_gt0 // mulr_gt0 //; lra.
  have [d1 [hd1 h1]] := hc _ (hBv a ha) e' he'.
  have [d2 [hd2 h2]] := hc _ (hBA a ha) e' he'.
  exists (Num.min d1 d2); split; first by rewrite lt_min hd1 hd2.
  move=> h hh hs w.
  have hs1 : NX h < d1 by apply: lt_le_trans hs _; rewrite ge_min lexx.
  have hs2 : NX h < d2.
    by apply: lt_le_trans hs _; rewrite ge_min lexx orbT.
  have heq : a + t *: v + h = a + h + t *: v by rewrite addrAC.
  have hA1 : A (a + t *: v + h) by rewrite heq; exact: hBv.
  have hb1 := h1 h hA1 hs1 w.
  have hb2 := h2 h (hBA _ hh) hs2 w.
  rewrite heq in hb1.
  rewrite hom_subE !hom_scaleE !hom_subE -scalerBr.
  rewrite (real_seminorm_scale hNW.1) -/c.
  have hsplit : Du (a + h + t *: v) w - Du (a + h) w -
      (Du (a + t *: v) w - Du a w) =
      (Du (a + h + t *: v) - Du (a + t *: v)) w -
      (Du (a + h) - Du a) w.
    by rewrite !hom_subE difference_quotient_subrACA.
  rewrite hsplit.
  have hT := real_seminorm_triangle hNW.1
    ((Du (a + h + t *: v) - Du (a + t *: v)) w) (- (Du (a + h) - Du a) w).
  rewrite (real_seminorm_negate hNW.1) in hT.
  have hNv := real_seminorm_nonnegative hNW.1 ((Du (a + h + t *: v) -
    Du (a + t *: v)) w).
  have hNw := real_seminorm_nonnegative hNX.1 w.
  have hsum := lerD hb1 hb2.
  have hT' : NW ((Du (a + h + t *: v) - Du (a + t *: v)) w -
      (Du (a + h) - Du a) w) <= 2 * e' * NX w by lra.
  apply: le_trans (ler_wpM2l hc0 hT') _.
  have hpos : 2 * (c + 1) != 0 by apply: lt0r_neq0; lra.
  have hq : e' * (2 * (c + 1)) = e by rewrite /e' divfK.
  have he2 : c * (2 * e') <= e by nra.
  nra.
Qed.
End DifferenceQuotientGeneric.

Section DifferenceQuotientEuclidean.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation e := (@coordinate_basis R m).

(** Source for [difference_quotient]: f_nu(x) = nu [f(x + nu^-1 e_i)
    - f(x)] in Federer 5.2.15, p. 555, with t = nu^-1. *)
Definition difference_quotient (u : X -> Y) (i : 'I_m) (t : R) : X -> Y :=
  fun x => t^-1 *: (u (x + t *: e i) - u x).

Let difference_quotientE u i t :
  difference_quotient u i t = difference_quotient_dir u (e i) t.
Proof. by []. Qed.

Let basis_norm (i : 'I_m) : NX (e i) = 1.
Proof.
apply: (inner_norm_value _ ler01).
rewrite euclidean_inner_basis.
by rewrite /coordinate_basis ffunE eqxx expr1n.
Qed.

(** Source for [current_map_differential_class_one_field]: the
    actual differential Df of a map of class 1 is its class-one field,
    Federer 3.1.1, p. 210, as used in 5.2.15, p. 556. *)
Lemma current_map_differential_class_one_field (A : set X) (g : X -> Y) :
  norm_class GX GY A g 1%N -> is_norm_class_one_field NX NY A g (D A g).
Proof.
move=> hg; have [F hF] := (@norm_class_firstP R X Y NX NY GX GY A g).1 hg.
have hFD a : A a -> F a = D A g a.
  move=> ha; apply: esym; apply: current_map_differential_unique.
  exact: norm_class_one_differential hF _ ha.
split; first exact: norm_class_one_zero hF.
- by move=> a ha; rewrite -hFD //; exact: norm_class_one_differential hF _ ha.
- move=> a ha e0 he0.
  have [d [hd hb]] := norm_class_one_continuity hF ha he0.
  exists d; split=> // h hh hs v.
  by rewrite -hFD // -hFD //; exact: hb.
Qed.

(** Source for [current_map_differential_open_subset]: the
    differential is local, Federer 3.1.1, p. 209: on an open subset
    A' of A the differentials relative to A' and A agree. *)
Lemma current_map_differential_open_subset (A A' : set X) (g : X -> Y) x :
  norm_class GX GY A g 1%N -> A' `<=` A -> norm_domain_interior NX A' x ->
  D A' g x = D A g x.
Proof.
move=> hg hA hx.
have hxA' : A' x := norm_domain_interior_member GX hx.
apply: current_map_differential_unique.
apply: (norm_differential_restrict (fun y h => hA y h) hx).
exact: norm_class_one_differential
  (current_map_differential_class_one_field hg) _ (hA _ hxA').
Qed.

(** Source for [norm_class_one_open_subset]: a map of class 1 on A
    is of class 1 on every open subset A' of A, Federer 3.1.1,
    p. 210. *)
Lemma norm_class_one_open_subset (A A' : set X) (g : X -> Y) :
  norm_class GX GY A g 1%N -> A' `<=` A ->
  (forall y, A' y -> norm_domain_interior NX A' y) ->
  norm_class GX GY A' g 1%N.
Proof.
move=> hg hA hA'.
have hF := current_map_differential_class_one_field hg.
apply: (@norm_class_firstP R X Y NX NY GX GY A' g).2.
exists (D A g); split.
- move=> a ha; split; first exact: hA'.
  have [_ hc] := norm_class_one_zero hF (hA _ ha).
  move=> e0 he0; have [d [hd hb]] := hc e0 he0.
  by exists d; split=> // h hh; apply: hb; exact: hA.
- move=> a ha.
  apply: (norm_differential_restrict (fun y h => hA y h) (hA' a ha)).
  exact: norm_class_one_differential hF _ (hA _ ha).
- move=> a ha e0 he0.
  have [d [hd hb]] := norm_class_one_continuity hF (hA _ ha) he0.
  by exists d; split=> // h hh; apply: hb; exact: hA.
Qed.

(** Source for [metric_open_ball_coordinate_shift]: in Federer
    5.2.15, p. 555, x + nu^-1 e_i belongs to U(b, rho) when x belongs
    to U(b, rho - d) and nu^-1 <= d. *)
Lemma metric_open_ball_coordinate_shift (b : T) (rho d t : R) (i : 'I_m)
    (x : X) :
  0 <= t -> t <= d -> U b (rho - d) x -> U b rho (x + t *: e i).
Proof.
move=> ht htd hx.
change (is_true (NX (b - x) < rho - d)) in hx.
change (is_true (NX (b - (x + t *: e i)) < rho)).
have heq : b - (x + t *: e i) = (b - x) + (- (t *: e i)).
  by rewrite opprD addrA.
rewrite heq; apply: le_lt_trans (real_seminorm_triangle GX.1 _ _) _.
rewrite (real_seminorm_negate GX.1) (real_seminorm_scale GX.1) basis_norm.
by rewrite mulr1 ger0_norm //; lra.
Qed.

Let ball_sub (b : T) (rho d : R) : 0 <= d -> U b (rho - d) `<=` U b rho.
Proof.
move=> hd x; rewrite /metric_open_ball /= => hx; lra.
Qed.

(** Source for [difference_quotient_class_one_field]: Federer 5.2.15,
    p. 556, "f_nu is of class 1", with
    D f_nu(x) = t^-1 (Df(x + t e_i) - Df(x)). *)
Lemma difference_quotient_class_one_field (u : X -> Y) (i : 'I_m)
    (b : T) (rho d t : R) :
  0 < t -> t <= d -> norm_class GX GY (U b rho) u 1%N ->
  is_norm_class_one_field NX NY (U b (rho - d)) (difference_quotient u i t)
    (fun x => t^-1 *: (D (U b rho) u (x + t *: e i) - D (U b rho) u x)).
Proof.
move=> ht htd hu.
rewrite difference_quotientE.
apply: (difference_quotient_dir_class_one GX GY
  (current_map_differential_class_one_field hu)).
- by move=> y hy; exact: elliptic_euclidean_ball_interior.
- by apply: ball_sub; lra.
- by move=> y hy; apply: (metric_open_ball_coordinate_shift (d := d)) => //;
    exact: ltW.
Qed.

(** Source for [difference_quotient_class_one]: Federer 5.2.15,
    p. 556, "f_nu is of class 1" on U(b, rho - d). *)
Lemma difference_quotient_class_one (u : X -> Y) (i : 'I_m) (b : T)
    (rho d t : R) :
  0 < t -> t <= d -> norm_class GX GY (U b rho) u 1%N ->
  norm_class GX GY (U b (rho - d)) (difference_quotient u i t) 1%N.
Proof.
move=> ht htd hu; apply: (@norm_class_firstP R X Y NX NY GX GY _ _).2.
by eexists; exact: difference_quotient_class_one_field.
Qed.

(** Source for [difference_quotient_differential]: the differential
    of f_nu in Federer 5.2.15, p. 556. *)
Lemma difference_quotient_differential (u : X -> Y) (i : 'I_m) (b : T)
    (rho d t : R) (x : X) :
  0 < t -> t <= d -> norm_class GX GY (U b rho) u 1%N ->
  U b (rho - d) x ->
  D (U b (rho - d)) (difference_quotient u i t) x =
    t^-1 *: (D (U b rho) u (x + t *: e i) - D (U b rho) u x).
Proof.
move=> ht htd hu hx; apply: current_map_differential_unique.
exact: norm_class_one_differential
  (difference_quotient_class_one_field i ht htd hu) _ hx.
Qed.

(** Source for [difference_quotient_holder_bound]: Federer 5.2.15,
    p. 556, h_delta(D f_nu) <= 2 nu h_delta(Df). *)
Lemma difference_quotient_holder_bound (u : X -> Y) (i : 'I_m) (b : T)
    (rho d t delta h : R) (S : set T) :
  0 < t -> t <= d -> norm_class GX GY (U b rho) u 1%N ->
  is_holder_bound (U b rho) (D (U b rho) u : T -> TH) delta h ->
  S `<=` U b (rho - d) ->
  is_holder_bound S
    (D (U b (rho - d)) (difference_quotient u i t) : T -> TH) delta
    (2 * h / t).
Proof.
move=> ht htd hu [h0 hh] hS.
split; first by apply: divr_ge0; [apply: mulr_ge0; [lra|]|exact: ltW].
move=> x y hx hy.
rewrite !inner_metric_distanceE.
rewrite (difference_quotient_differential i ht htd hu (hS _ hx)).
rewrite (difference_quotient_differential i ht htd hu (hS _ hy)).
rewrite -scalerBr difference_quotient_subrACA (real_seminorm_scale GH.1).
have hx' := metric_open_ball_coordinate_shift i (ltW ht) htd (hS _ hx).
have hy' := metric_open_ball_coordinate_shift i (ltW ht) htd (hS _ hy).
have hd0 : 0 <= d by apply: le_trans htd; exact: ltW.
have hxB := ball_sub hd0 (hS _ hx).
have hyB := ball_sub hd0 (hS _ hy).
have h1 := hh _ _ hx' hy'.
have h2 := hh _ _ hxB hyB.
rewrite !inner_metric_distanceE in h1 h2.
have hxy : x + t *: e i - (y + t *: e i) = x - y.
  by rewrite opprD addrACA subrr addr0.
rewrite hxy in h1.
have hT := real_seminorm_triangle GH.1
  (D (U b rho) u (x + t *: e i) - D (U b rho) u (y + t *: e i))
  (- (D (U b rho) u x - D (U b rho) u y)).
rewrite (real_seminorm_negate GH.1) in hT.
rewrite ger0_norm ?invr_ge0; last exact: ltW.
have hti : 0 <= t^-1 by rewrite invr_ge0 ltW.
apply: le_trans (ler_wpM2l hti hT) _.
have hE : 2 * h / t * real_power (NX (x - y)) delta =
    t^-1 * (2 * h * real_power (NX (x - y)) delta) by ring.
rewrite hE; apply: ler_wpM2l=> //; lra.
Qed.
(** Source for [difference_quotient_holder_constant]: Federer 5.2.15,
    p. 556, h_delta(D f_nu) <= 2 nu h_delta(Df), with the Hölder
    constants of 5.2.1, p. 532. *)
Lemma difference_quotient_holder_constant (u : X -> Y) (i : 'I_m) (b : T)
    (rho d t delta : R) (S : set T) :
  0 < t -> t <= d -> norm_class GX GY (U b rho) u 1%N ->
  (holder_constant (U b rho) (D (U b rho) u : T -> TH) delta < +oo)%E ->
  S `<=` U b (rho - d) ->
  (holder_constant S
    (D (U b (rho - d)) (difference_quotient u i t) : T -> TH) delta <=
   (2 / t)%:E * holder_constant (U b rho) (D (U b rho) u : T -> TH) delta)%E.
Proof.
move=> ht htd hu hfin hS.
have h0 := holder_constant_nonnegative (U b rho)
  (D (U b rho) u : T -> TH) delta.
have hle : (holder_constant (U b rho) (D (U b rho) u : T -> TH) delta <=
    (fine (holder_constant (U b rho) (D (U b rho) u : T -> TH) delta))%:E)%E.
  by rewrite fineK // ge0_fin_numE.
set c := fine _ in hle.
have hB := difference_quotient_holder_bound i ht htd hu
  (holder_constant_finite_bound hle) hS.
apply: le_trans (holder_constant_least_finite hB) _.
have hc : (holder_constant (U b rho) (D (U b rho) u : T -> TH) delta =
    c%:E)%E by rewrite /c fineK // ge0_fin_numE.
by rewrite hc -EFinM lee_fin mulrAC.
Qed.

(** Source for [hilbert_hom_apply_bound]: |L(v)| <= ||L|| |v| <= |L| |v|
    for the norm of 1.7.6, p. 33, and the Hilbert norm of 1.7.9,
    as used for D_i f(x) = Df(x)(e_i) in Federer 5.2.15, p. 556. *)
Lemma hilbert_hom_apply_bound (L : H) (v : X) : NY (L v) <= NH L * NX v.
Proof.
apply: le_trans (hom_operator_norm_bound hX hY (@coordinate_basisP R m) L v) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
exact: euclidean_operator_le_hilbert_norm.
Qed.

(** Source for [difference_quotient_uniform]: Federer 5.2.15, p. 557,
    "the functions f_nu converge to D_i f uniformly on B(b, rho - d)":
    by the mean value inequality of 3.1.1, p. 211,
    |f_nu(x) - D_i f(x)| <= h nu^-delta when h is a Hölder constant
    of Df. *)
Lemma difference_quotient_uniform (u : X -> Y) (i : 'I_m) (b : T)
    (rho d t delta h : R) (x : X) :
  0 < t -> t <= d -> 0 < delta -> norm_class GX GY (U b rho) u 1%N ->
  is_holder_bound (U b rho) (D (U b rho) u : T -> TH) delta h ->
  U b (rho - d) x ->
  NY (difference_quotient u i t x - D (U b rho) u x (e i)) <=
    h * real_power t delta.
Proof.
move=> ht htd hdel hu [h0 hh] hx.
pose A := U b rho.
pose L := D A u x.
have hF := current_map_differential_class_one_field hu.
have hd0 : 0 <= d by apply: le_trans htd; exact: ltW.
have hxA : A x := ball_sub hd0 hx.
have hL : norm_bounded_linear NX NY L.
  exact: (norm_differential_bounded (norm_class_one_differential hF hxA)).
pose Sg := [set y : X | exists s, 0 <= s <= t /\ y = x + s *: e i].
have hSg : is_inner_convex Sg.
  move=> y z [s1 [/andP [hs1 hs1'] ->]] [s2 [/andP [hs2 hs2'] ->]] l hl0 hl1.
  exists ((1 - l) * s1 + l * s2); split.
    by apply/andP; split; nra.
  by rewrite !scalerDr !scalerA addrACA -scalerDl subrK scale1r scalerDl.
have hSgA y : Sg y -> A y.
  move=> [s [/andP [hs hs'] ->]].
  exact: (metric_open_ball_coordinate_shift (d := d)) (le_trans hs' htd) hx.
pose M := h * real_power t delta.
have hM : 0 <= M by apply: mulr_ge0=> //; exact: real_power_nonnegative.
have hDer a : Sg a -> exists L' : Hom X Y,
    has_norm_differential NX NY A (fun y => u y + (-1) *: L y) a L' /\
    forall v, NY (L' v) <= M * NX v.
  move=> ha; have haA := hSgA a ha.
  have hua := norm_class_one_differential hF haA.
  have hLa := norm_differential_linear GX GY
    (norm_differential_interior hua) hL.
  have hLs := norm_differential_scale GX GY (-1) hLa.
  have hadd := norm_differential_add GY hua hLs.
  exists (D A u a + (-1) *: L); split; first exact: hadd.
  move=> v; rewrite scaleN1r.
  apply: le_trans (hilbert_hom_apply_bound _ v) _.
  apply: ler_wpM2r; first exact: inner_norm_nonnegative.
  have hb := hh _ _ haA hxA.
  rewrite !inner_metric_distanceE in hb.
  apply: le_trans hb _; apply: ler_wpM2l=> //.
  case: ha=> [s [/andP [hs hs'] ->]].
  apply: real_power_monotone=> //; first exact: inner_norm_nonnegative.
  have -> : x + s *: e i - x = s *: e i by rewrite addrC addKr.
  by rewrite (real_seminorm_scale GX.1) basis_norm mulr1 ger0_norm.
have hx0 : Sg x by exists 0; split; [rewrite lexx ltW|rewrite scale0r addr0].
have hxt : Sg (x + t *: e i) by exists t; split; [rewrite lexx ltW|].
have hcv := norm_differential_convex_bound GX GY hSg hM hDer hxt hx0.
have hsub : x + t *: e i - x = t *: e i by rewrite addrC addKr.
rewrite hsub (real_seminorm_scale GX.1) basis_norm mulr1 ger0_norm in hcv;
  last exact: ltW.
have hEq : difference_quotient u i t x - L (e i) =
    t^-1 *: (u (x + t *: e i) + (-1) *: L (x + t *: e i) -
      (u x + (-1) *: L x)).
  have hLlin : L (x + t *: e i) = L x + t *: L (e i).
    by rewrite [x + _]addrC [L x + _]addrC; exact: hom_linear.
  rewrite !scaleN1r hLlin difference_quotient_regroup scalerBr scalerA.
  by rewrite mulVf ?scale1r //; apply: lt0r_neq0.
rewrite hEq (real_seminorm_scale GY.1) ger0_norm ?invr_ge0; last exact: ltW.
have hti : 0 <= t^-1 by rewrite invr_ge0 ltW.
apply: le_trans (ler_wpM2l hti hcv) _.
by rewrite mulrCA mulVf ?mulr1 //; apply: lt0r_neq0.
Qed.

(** Source for [difference_quotient_sup_bound]: Federer 5.2.15,
    p. 556, |f_nu|_{b,rho-d} <= |D_i f|_{b,rho}, in the form of the
    pointwise bound |f_nu(x)| <= |Df(x)| + h nu^-delta. *)
Lemma difference_quotient_sup_bound (u : X -> Y) (i : 'I_m) (b : T)
    (rho d t delta h : R) (x : X) :
  0 < t -> t <= d -> 0 < delta -> norm_class GX GY (U b rho) u 1%N ->
  is_holder_bound (U b rho) (D (U b rho) u : T -> TH) delta h ->
  U b (rho - d) x ->
  NY (difference_quotient u i t x) <=
    NH (D (U b rho) u x) + h * real_power t delta.
Proof.
move=> ht htd hdel hu hh hx.
have hU := difference_quotient_uniform i ht htd hdel hu hh hx.
have heq : difference_quotient u i t x =
    D (U b rho) u x (e i) +
    (difference_quotient u i t x - D (U b rho) u x (e i)).
  by rewrite addrC subrK.
rewrite heq; apply: le_trans (real_seminorm_triangle GY.1 _ _) _.
apply: lerD=> //.
by apply: le_trans (hilbert_hom_apply_bound _ _) _; rewrite basis_norm mulr1.
Qed.

(** Source for [current_differential_holder_sup]: the supremum of
    |Df| on U(b, rho) is at most |Df(b)| + rho^delta h_delta(Df),
    Federer 5.2.15, p. 555. *)
Lemma current_differential_holder_sup (u : X -> Y) (b : T)
    (rho delta h : R) (x : X) :
  0 < delta -> is_holder_bound (U b rho) (D (U b rho) u : T -> TH) delta h ->
  U b rho x ->
  NH (D (U b rho) u x) <= NH (D (U b rho) u b) + h * real_power rho delta.
Proof.
move=> hdel [h0 hh] hx.
have hb : U b rho b.
  rewrite /metric_open_ball /= mdistxx.
  by apply: le_lt_trans hx; exact: mdist_ge0.
have h1 := hh _ _ hx hb; rewrite !inner_metric_distanceE in h1.
have heq : D (U b rho) u x = D (U b rho) u b +
    (D (U b rho) u x - D (U b rho) u b) by rewrite addrC subrK.
rewrite heq; apply: le_trans (real_seminorm_triangle GH.1 _ _) _.
apply: lerD=> //; apply: le_trans h1 _; apply: ler_wpM2l=> //.
apply: real_power_monotone=> //; first exact: inner_norm_nonnegative.
rewrite (real_seminorm_subtract GX.1); apply: ltW.
by move: hx; rewrite /metric_open_ball /= inner_metric_distanceE.
Qed.
End DifferenceQuotientEuclidean.
