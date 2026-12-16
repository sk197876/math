(** OpenAI (2026), Lemma 8.1. Quadratic estimates and their first derivatives. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormRegularity
  NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormOperatorNormUP NormRegularityDerivativeField NormClassOneLocalLipschitz
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed.
From Federer Require Import NormLinearDomainLaws NormDifferentialConvexBound
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormRegularityBilinear
  NormBoundedBilinearUP NormRegularityOperations NormRegularityLinearMaps NormDifferentialFiniteCalculus.
From OpenAI2026aer Require Import InwardGaugeLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardSecondOrder.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variables (A : set X) (f : X -> Y).


(** Source for [aer_inward_quadratic]: blueprint in:collar
    and in:frequency, eq:in:horizontalidentity. On each small
    ball the field has size bounded by a constant times the
    squared radius. Its derivative loses one power. *)
Definition aer_inward_quadratic :=
  exists L d D, [ /\ 1 <= L, 0 < d <= 1, is_norm_class_one_field NX NY A f D &
    forall r, 0 < r <= d -> forall x, NX x < r ->
      [ /\ A x, NY (f x) <= L*r^+2 & forall v, NY (D x v) <= L*r*NX v ] ].

(** Source for [aer_inward_second_order]: blueprint in:collar.
    Apply the Lipschitz bound to the differential and integrate
    its bound on a convex ball. *)
Lemma aer_inward_second_order :
  A 0 -> norm_class gx gy A f 2%N -> f 0 = 0 ->
  has_norm_differential NX NY A f 0 0 -> aer_inward_quadratic.
Proof.
move=> origin reg zero flat.
have [D field] := (@norm_class_firstP R X Y NX NY gx gy A f).1
  (norm_class_lower (leqnSn 1) reg).
have diff x (ax : A x) := norm_class_one_differential field ax.
have nil := norm_differential_unique gx gy (diff _ origin) flat.
have [L [b [lp bp enter _ near]]] := @aer_inward_gauge_lipschitz R X Y NX NY gx gy
  A f D origin reg diff.
pose d := Num.min b 1.
have size : 0 < d <= 1 by rewrite /d lt_min bp ltr01 ge_min lexx orbT.
exists L,d,D; split=> // r /andP[rp rd].
have rb := le_trans rd (ltac:(by rewrite /d ge_min lexx) : d <= b).
have n0 : NX 0 < b by rewrite (real_seminorm_zero gx.1).
have ln := le_trans ler01 lp.
have rn := mulr_ge0 ln (ltW rp).
have bound x (nx : NX x < r) v : NY (D x v) <= L*r*NX v.
  have le := (near x 0 (lt_le_trans nx rb) n0).2 v.
  rewrite nil (lin0 (hom_eval_linear _)) !subr0 in le.
  exact (le_trans le (ler_wpM2r (real_seminorm_nonnegative gx.1 v) (ler_wpM2l ln (ltW nx)))).
pose U := [set x : X | NX (x-0) < r].
have step z (uz : U z) : exists P : Hom X Y,
    has_norm_differential NX NY A f z P /\ forall v, NY (P v) <= L*r*NX v.
  have nz : NX z < r by move: uz; rewrite /U /= subr0.
  exists (D z); split; first exact (diff _ (enter _ (lt_le_trans nz rb))).
  exact (bound _ nz).
move=> x nx; split.
- exact (enter _ (lt_le_trans nx rb)).
- have ux : U x by rewrite /U /= subr0.
  have u0 : U 0 by rewrite /U /= subrr (real_seminorm_zero gx.1).
  have le := @norm_differential_convex_bound R X Y NX NY gx gy A U f (L*r)
    (@norm_open_ball_convex R X NX gx 0 r) rn step x 0 ux u0.
  rewrite zero !subr0 in le.
  rewrite expr2 mulrA.
  exact (le_trans le (ler_wpM2l rn (ltW nx))).
exact (bound _ nx).
Qed.

(** Source for [aer_inward_first_order]: blueprint in:collar.
    A single constant controls a field and its differential
    near the centre. *)
Lemma aer_inward_first_order :
  A 0 -> norm_class gx gy A f 1%N ->
  exists L d D, [ /\ 1 <= L, 0 < d, is_norm_class_one_field NX NY A f D &
    forall x, NX x < d -> [ /\ A x, NY (f x) <= L & forall v, NY (D x v) <= L*NX v ] ].
Proof.
move=> origin reg.
have [D field] := (@norm_class_firstP R X Y NX NY gx gy A f).1 reg.
have [M [mn high]] := norm_differential_bounded (norm_class_one_differential field origin).
have [[a [ap domain]] cont] := norm_class_one_zero field origin.
have [b [bp near]] := cont _ ltr01.
have [c [cp next]] := norm_class_one_continuity field origin ltr01.
pose d := Num.min a (Num.min b c).
pose L := 1 + NY (f 0) + M.
have nn := real_seminorm_nonnegative gy.1 (f 0).
have lp : 1 <= L by rewrite /L; lra.
have dp : 0 < d by rewrite /d !lt_min ap bp cp.
exists L,d,D; split=> // x nx.
move: nx; rewrite /d !lt_min=> /andP[xa /andP[xb xc]].
have ax := domain x xa.
have le := near _ ax xb.
have dv := next _ ax xc.
rewrite add0r in ax le dv.
split=> //.
- have est := real_seminorm_triangle gy.1 (f x-f 0) (f 0).
  rewrite subrK in est.
  rewrite /L; lra.
move=> v.
have le0 := dv v; rewrite (linB (hom_eval_linear _)) mul1r in le0.
have est := real_seminorm_triangle gy.1 (D x v-D 0 v) (D 0 v).
rewrite subrK in est.
apply: (le_trans est); apply: (le_trans (lerD le0 (high v))).
rewrite -{1}[NX v]mul1r -mulrDl.
by apply: ler_wpM2r; [exact (real_seminorm_nonnegative gx.1 _)|rewrite /L; lra].
Qed.

End InwardSecondOrder.

Section InwardSecondProduct.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variables (A : set X) (f : X -> Y).
Variables (Z W : lmodType R) (NZ : Z -> R) (NW : W -> R).
Hypotheses (gz : is_real_norm NZ) (gw : is_real_norm NW).
Variables (g : X -> Z) (B : Y -> Z -> W).
Hypotheses (bil : bilinear B) (sizeB : forall y z, NW (B y z) <= NY y * NZ z).

(** Source for [aer_inward_second_product]: blueprint in:collar.
    The second factor needs only one continuous derivative. *)
Theorem aer_inward_second_product :
  A 0 -> @aer_inward_quadratic R X Y NX NY A f -> norm_class gx gz A g 1%N ->
  @aer_inward_quadratic R X W NX NW A (fun x => B (f x) (g x)).
Proof.
move=> origin [K [a [P [kp /andP[ap a1] df high]]]] cg.
have [L [b [Q [lp bp dg cap]]]] := @aer_inward_first_order R X Z NX NZ gx gz A g origin cg.
have bound y z : NW (B y z) <= 1 * (NY y * NZ z) by rewrite mul1r; exact (sizeB y z).
have bb : norm_bounded_bilinear NY NZ NW B by split=> //; exists 1; split=> //; exact ler01.
have cf := (@norm_class_firstP R X Y NX NY gx gy A f).2 (ex_intro _ _ df).
have reg := @norm_class_bilinear R X Y Z W NX NY NZ NW gx gy gz gw A f g B 1 bb cf cg.
have [D out] := (@norm_class_firstP R X W NX NW gx gw A _).1 reg.
pose d := Num.min a b.
have ka : 0 <= K := le_trans ler01 kp.
have la : 0 <= L := le_trans ler01 lp.
have big := ler_pM ler01 ler01 kp lp.
rewrite mul1r in big.
have size : 0 < d <= 1 by rewrite /d lt_min ap bp ge_min a1.
have total : 1 <= 2*K*L by rewrite -mulrA; lra.
exists (2*K*L),d,D; split=> // r /andP[rp rd] x nx.
move: rd; rewrite /d le_min=> /andP[ra rb].
have rr := ltW rp.
have small : r^+2 <= r by rewrite expr2; exact (ler_piMr rr (le_trans ra a1)).
have [ax h0 h1] := high r (introT andP (conj rp ra)) x nx.
have [_ c0 c1] := cap _ (lt_le_trans nx rb).
split=> //.
- apply: (le_trans (sizeB _ _)).
  apply: (le_trans (ler_pM (real_seminorm_nonnegative gy.1 _) (real_seminorm_nonnegative gz.1 _) h0 c0)).
  rewrite mulrAC; apply: ler_wpM2r; first exact (exprn_ge0 2 rr).
  by rewrite -mulrA; lra.
move=> u.
have rule := @norm_differential_bilinear_product R X Y Z W NX NY NZ NW gx gy gz gw
  B bil 1 A f g x (P x) (Q x) ler01 bound
  (norm_class_one_differential df ax) (norm_class_one_differential dg ax).
rewrite (norm_differential_unique gx gw (norm_class_one_differential out ax) rule).
change (is_true (NW (B (P x u) (g x)+B (f x) (Q x u)) <= 2*K*L*r*NX u)).
have first := le_trans (sizeB _ _) (ler_pM (real_seminorm_nonnegative gy.1 _)
  (real_seminorm_nonnegative gz.1 _) (h1 u) c0).
have second := le_trans (sizeB _ _) (ler_pM (real_seminorm_nonnegative gy.1 _)
  (real_seminorm_nonnegative gz.1 _) (le_trans h0 (ler_wpM2l ka small)) (c1 u)).
apply: (le_trans (real_seminorm_triangle gw.1 _ _)).
apply: (le_trans (lerD first second)).
by rewrite le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End InwardSecondProduct.
