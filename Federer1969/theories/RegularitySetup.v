(** Federer (1969), 5.2.15, p. 555: the choice of M and c, the
    Lipschitz bound Lip[f | B(b, rho)] <= ||Df(b)|| + rho^delta h_delta(Df)
    and the Hölder bound h_delta[psi | B(b, rho)] <= 1 + Lip[f | B(b, rho)]
    + h_delta(Df) of the map psi(x) = [x, f(x), Df(x)] for small rho.
    The numbers c < c0 and M are chosen so that every form within
    distance c0 - c of A(b) has ellipticity bound c and norm at most M;
    this replaces the open set Delta of p. 555. The norm of the product
    R^m x R^(n-m) x Hom(R^m, R^(n-m)) is that of 1.7.11, p. 36. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP InnerProductUP InnerNorm
  InnerMetric HilbertFormCompactness ProductInner NormDifferentialUP
  NormClassOneUP NormRegularity NormDifferentialConvexBound InnerConvex
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomInnerCharts CoveringFamilyUP SymmetricForms
  SymmetricOperatorNorm SymmetricOperatorNormUP CurrentMapDifferential
  RealPower RealPowerExponentOrder HolderConstant EllipticSystemForms
  RegularityStatement DifferenceQuotientBasics RegularityJetBounds
  RegularityEllipticPerturbation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegularitySetup.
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
Local Notation NR := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation TH := (inner_metric_space hH).
Local Notation hXY := (product_inner_productP hX hY).
Local Notation hP := (product_inner_productP hXY hH).
Local Notation P := ((X * Y) * H)%type.
Local Notation NP := (inner_norm hP).
Local Notation D := (@current_map_differential R m k).
Local Notation U := (@metric_open_ball R T).
Local Notation lift := (@regularity_lift R m k).

(** Source for [regularity_product_norm_sqr]: the norm of the
    product of 1.7.11, p. 36, used for psi in Federer 5.2.15,
    p. 555. *)
Lemma regularity_product_norm_sqr (u : P) :
  NP u ^+ 2 = NX u.1.1 ^+ 2 + NY u.1.2 ^+ 2 + NH u.2 ^+ 2.
Proof. by rewrite !inner_norm_sqr !product_innerE. Qed.

(** Source for [regularity_product_norm_le]: |[x, y, s]| <= |x| +
    |y| + ||s||, Federer 1.7.11, p. 36. *)
Lemma regularity_product_norm_le (u : P) :
  NP u <= NX u.1.1 + NY u.1.2 + NH u.2.
Proof.
have h1 := inner_norm_nonnegative hX u.1.1.
have h2 := inner_norm_nonnegative hY u.1.2.
have h3 := inner_norm_nonnegative hH u.2.
have h0 := inner_norm_nonnegative hP u.
have hs := regularity_product_norm_sqr u.
have hsq : NP u ^+ 2 <= (NX u.1.1 + NY u.1.2 + NH u.2) ^+ 2.
  by rewrite hs; nra.
by rewrite -(@ler_pXn2r _ 2%N isT) ?nnegrE ?addr_ge0.
Qed.

(** Source for [regularity_product_norm_hom]: |[0, 0, s]| = ||s||,
    Federer 1.7.11, p. 36. *)
Lemma regularity_product_norm_hom (s : H) : NP ((0, 0), s) = NH s.
Proof.
apply: (inner_norm_value hP (inner_norm_nonnegative hH s)).
have h := regularity_product_norm_sqr ((0, 0), s).
rewrite /= !inner_norm0 expr0n /= !add0r in h.
by rewrite -h inner_norm_sqr.
Qed.

(** Source for [regularity_open_ball_norm]: the open ball U(b, r) of
    Federer 2.8.1, p. 141, in norm form. *)
Lemma regularity_open_ball_norm (b : T) (r : R) :
  U b r = [set z | NX (z - b) < r].
Proof.
apply/seteqP; split=> z /=.
  by rewrite /metric_open_ball /= inner_metric_distanceE -opprB inner_normN.
by rewrite /metric_open_ball /= inner_metric_distanceE -opprB inner_normN.
Qed.

(** Source for [regularity_lipschitz_ball]: Federer 5.2.15, p. 555,
    Lip[f | B(b, rho)] <= ||Df(b)|| + rho^delta h_delta(Df), by the
    mean value estimate 2.2.7, p. 64. *)
Lemma regularity_lipschitz_ball (U0 : set X) (f : X -> Y) (b : T)
    (rho delta h : R) :
  norm_class GX GY U0 f 1%N -> U b rho `<=` U0 -> 0 < delta ->
  is_holder_bound (U b rho) (D U0 f : T -> TH) delta h ->
  forall x y, U b rho x -> U b rho y ->
    NY (f x - f y) <= (NH (D U0 f b) + h * real_power rho delta) *
      NX (x - y).
Proof.
move=> hf hsub hd [h0 hH] x y hx hy.
have hb : U b rho b.
  rewrite /metric_open_ball /= mdistxx.
  exact: le_lt_trans (mdist_ge0 b x) hx.
have hF := current_map_differential_class_one_field hf.
have hM : 0 <= NH (D U0 f b) + h * real_power rho delta.
  by rewrite addr_ge0 ?inner_norm_nonnegative ?mulr_ge0
    ?real_power_nonnegative.
have hC : is_inner_convex (U b rho).
  by rewrite regularity_open_ball_norm; exact: (regularity_norm_ball_convex GX).
apply: (@norm_differential_convex_bound R X Y NX NY GX GY U0 (U b rho) f _
  hC hM _ x y hx hy)=> a ha.
exists (D U0 f a); split.
  exact: norm_class_one_differential hF _ (hsub a ha).
move=> v; apply: le_trans (hilbert_hom_apply_bound _ _) _.
apply: ler_wpM2r; first exact: inner_norm_nonnegative.
have hab := hH a b ha hb.
rewrite inner_metric_distanceE in hab.
have -> : D U0 f a = D U0 f b + (D U0 f a - D U0 f b).
  by rewrite addrC subrK.
apply: le_trans (real_seminorm_triangle GH.1 _ _) _.
rewrite lerD2l; apply: le_trans hab _.
apply: ler_wpM2l=> //; apply: real_power_monotone=> //.
- exact: mdist_ge0.
- move: ha; rewrite /metric_open_ball /= !inner_metric_distanceE.
  by rewrite -opprB inner_normN => /ltW.
Qed.

(** Source for [regularity_lift_holder]: Federer 5.2.15, p. 555,
    h_delta[psi | S] <= 1 + Lip[f | S] + h_delta(Df | S) at distances
    at most 1, for psi(x) = [x, f(x), Df(x)]. *)
Lemma regularity_lift_holder (U0 : set X) (f : X -> Y) (S : set T)
    (delta h L : R) :
  0 < delta -> delta <= 1 -> 0 <= L ->
  is_holder_bound S (D U0 f : T -> TH) delta h ->
  (forall x y, S x -> S y -> NY (f x - f y) <= L * NX (x - y)) ->
  forall x y, S x -> S y -> NX (x - y) <= 1 ->
    NP (lift U0 f x - lift U0 f y) <=
      (1 + L + h) * real_power (NX (x - y)) delta.
Proof.
move=> hd hd1 hL [h0 hH] hLip x y hx hy hxy.
set d := NX (x - y).
have hd0 : 0 <= d := inner_norm_nonnegative hX _.
have hdd : d <= real_power d delta.
  have hq := real_power_exponent_order_below_one hd0 hxy hd hd1.
  by rewrite real_power_one_exponent in hq.
apply: le_trans (regularity_product_norm_le _) _.
have hD := hH x y hx hy; rewrite inner_metric_distanceE in hD.
have hF := hLip x y hx hy.
rewrite /= /lift /regularity_lift /=.
have hp := real_power_nonnegative d delta.
have h1 : NX (x - y) <= real_power d delta by [].
have h2 : NY (f x - f y) <= L * real_power d delta.
  by apply: le_trans hF _; apply: ler_wpM2l.
have h3 : NH (D U0 f x - D U0 f y) <= h * real_power d delta by [].
rewrite !mulrDl mul1r.
by apply: lerD; [apply: lerD|].
Qed.

(** Source for [regularity_lift_holder_ball]: Federer 5.2.15,
    p. 555, the Hölder bound of psi on U(b, rho) for rho <= 1/2. *)
Lemma regularity_lift_holder_ball (U0 : set X) (f : X -> Y) (b : T)
    (rho delta h L : R) :
  0 < delta -> delta <= 1 -> 0 <= L -> rho <= 1 / 2 ->
  is_holder_bound (U b rho) (D U0 f : T -> TH) delta h ->
  (forall x y, U b rho x -> U b rho y -> NY (f x - f y) <= L * NX (x - y)) ->
  forall x y, U b rho x -> U b rho y ->
    NP (lift U0 f x - lift U0 f y) <=
      (1 + L + h) * real_power (NX (x - y)) delta.
Proof.
move=> hd hd1 hL hr hH hLip x y hx hy.
apply: (regularity_lift_holder hd hd1 hL hH hLip hx hy).
move: hx hy; rewrite regularity_open_ball_norm /= => hx hy.
have -> : x - y = (x - b) - (y - b) by rewrite opprB addrA subrK.
apply: le_trans (real_seminorm_triangle GX.1 _ _) _.
rewrite inner_normN; lra.
Qed.

(** Source for [regularity_two_tuple]: a pair of arguments of a
    two-form, Federer 1.10.1, p. 43. *)
Lemma regularity_two_tuple (V : Type) (t : 2.-tuple V) :
  t = [tuple tnth t ord0; tnth t ord_max].
Proof.
case: t=> [[|a [|b [|c s]]] hs] //.
by apply: val_inj; rewrite /= !(tnth_nth a).
Qed.

(** Source for [regularity_form_distance]: a bound for the norm of
    1.10.5, p. 47, of a difference of two-forms on Hom(R^m, R^(n-m))
    from the values on pairs, as used for D^2 G near psi(b) in
    Federer 5.2.15, p. 555. *)
Lemma regularity_form_distance (A0 A1 : S_m H R^o 2) (e : R) :
  0 <= e ->
  (forall s t : H, `|A1 [tuple s; t] - A0 [tuple s; t]| <= e * NH s * NH t) ->
  (symmetric_operator_norm GH.1 NR (A0 - A1)%R <= e%:E)%E.
Proof.
move=> he hb; apply/symmetric_operator_norm_bound=> t ht.
have -> : (A0 - A1)%R t = A0 t - A1 t by [].
rewrite (regularity_two_tuple t) distrC.
apply: le_trans (hb _ _) _.
have h1 := ht ord0; have h2 := ht ord_max.
have hs := inner_norm_nonnegative hH (tnth t ord0).
have ht0 := inner_norm_nonnegative hH (tnth t ord_max).
rewrite -mulrA; rewrite -[X in _ <= X]mulr1; apply: ler_wpM2l=> //.
by rewrite -[1]mulr1; apply: ler_pM.
Qed.

(** Source for [regularity_ellipticity_setup]: Federer 5.2.15,
    p. 555, the choice of M and c for A(b): A(b) has an ellipticity
    bound c0 > c, ||A(b)|| < M, and each form within distance c0 - c
    of A(b) has ellipticity bound c and norm at most M. *)
Lemma regularity_ellipticity_setup (A0 : S_m H R^o 2) (M0 : R) :
  is_strongly_elliptic_form A0 ->
  (symmetric_operator_norm GH.1 NR A0 <= M0%:E)%E ->
  exists c M c0 : R, 0 < c /\ c <= M /\ c < c0 /\
    is_strong_ellipticity_bound A0 c0 /\ M0 < M /\
    forall A1 : S_m H R^o 2,
      (symmetric_operator_norm GH.1 NR (A0 - A1)%R <= (c0 - c)%:E)%E ->
      is_strong_ellipticity_bound A1 c /\
      (symmetric_operator_norm GH.1 NR A1 <= M%:E)%E.
Proof.
move=> [c0 hc0] hM0.
have hc0p : 0 < c0 := hc0.1.
pose M := Num.max M0 0 + c0.
have hmax : 0 <= Num.max M0 0 by rewrite le_max lexx orbT.
have hmax0 : M0 <= Num.max M0 0 by rewrite le_max lexx.
exists (c0 / 2), M, c0; split; first by rewrite divr_gt0.
split; first by rewrite /M; lra.
split; first lra.
split=> //; split; first by rewrite /M; lra.
move=> A1 hA1; split.
  have h := regularity_ellipticity_perturbation hc0 _ hA1.
  have -> : c0 / 2 = c0 - (c0 - c0 / 2) by ring.
  by apply: h; lra.
apply/symmetric_operator_norm_bound=> t ht.
have h1 := (symmetric_operator_norm_bound _ _ _ _).1 hM0 t ht.
have h2 := (symmetric_operator_norm_bound _ _ _ _).1 hA1 t ht.
have hEq : A1 t = A0 t - (A0 - A1)%R t.
  by rewrite [(A0 - A1)%R t]/= opprB addrC subrK.
rewrite hEq; apply: le_trans (ler_normB _ _) _.
rewrite /M; lra.
Qed.
End RegularitySetup.
