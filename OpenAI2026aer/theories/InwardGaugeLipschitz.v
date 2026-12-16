(** OpenAI (2026), Lemma 8.1. Local bounds for a twice continuously differentiable map. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals lra ring.
From Federer Require Import TensorUP Hom Bilinear RealNormUP NormRegularity
  NormDifferentialUP NormClassOneUP NormDifferentialDirectional
  NormOperatorNormUP NormRegularityDerivativeField NormClassOneLocalLipschitz
  ContinuousMultilinearUP ContinuousMultilinearNorm ContinuousMultilinearOne
  ContinuousMultilinearSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardGaugeLipschitz.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Variables (A : set X) (f : X -> Y) (D : X -> Hom X Y).
Hypotheses (origin : A 0) (reg : norm_class gx gy A f 2%N)
  (diff : forall x, A x -> has_norm_differential NX NY A f x (D x)).
Local Notation Z := (@ContinuousMultilinear.space R 1 X Y NX NY gx gy).
Local Notation eval := (@ContinuousMultilinear.evaluation R 1 X Y NX NY gx gy).
Local Notation N := (@ContinuousMultilinear.norm R 1 X Y NX NY gx gy).
Local Notation law := (@ContinuousMultilinear.laws R 1 X Y NX NY gx gy).
Local Notation gN := (continuous_multilinear_norm_is_norm gy law).


(** Source for [aer_inward_gauge_derivative]: blueprint st:centre
    and eq:in:bulksigned. Apply the local Lipschitz estimate to
    the first differential in the norm of one-linear maps. *)
Lemma aer_inward_gauge_derivative :
  exists L a, [ /\ 0 < L, 0 < a, (forall x, NX x < a -> A x) &
    forall x y, NX x < a -> NX y < a -> forall v,
      NY (D x v-D y v) <= L*NX (x-y)*NX v ].
Proof.
have [G [smooth field]] := @norm_class_derivative_field R X Y NX NY gx gy A f 1 reg.
have [L [a [lp [ap [enter local0]]]]] := @norm_class_one_local_lipschitz R X Z NX N gx gN
  A G 0 origin ((@norm_class_firstP R X Z NX N gx gN A G).1 smooth).
have inside x (nx : NX x < a) : A x by apply: enter; rewrite subr0.
exists L,a; split=> // x y nx ny v.
have le := local0 x y; rewrite !subr0 in le.
have dx := norm_differential_unique gx gy (@diff x (inside _ nx)) (field x (inside _ nx)).
have dy := norm_differential_unique gx gy (@diff y (inside _ ny)) (field y (inside _ ny)).
have bound := norm_operator_bound (continuous_multilinear_one_norm_laws law (G x-G y)) v.
have lin := @continuous_multilinear_one_operator_linear R X Y Z NX NY eval N law.
rewrite (linB lin) (linB (hom_eval_linear _)) in bound.
rewrite dx dy; exact (le_trans bound (ler_wpM2r (real_seminorm_nonnegative gx.1 v) (le nx ny))).
Qed.

(** Source for [aer_inward_gauge_lipschitz]: blueprint st:centre
    and eq:in:bulksigned. One constant bounds the map's
    Lipschitz constant, the differential and its Lipschitz
    constant near the origin. *)
Theorem aer_inward_gauge_lipschitz :
  exists L a, [ /\ 1 <= L, 0 < a, (forall x, NX x < a -> A x),
    (forall x, NX x < a -> forall v, NY (D x v) <= L*NX v) &
    forall x y, NX x < a -> NX y < a ->
      NY (f x-f y) <= L*NX (x-y) /\
      forall v, NY (D x v-D y v) <= L*NX (x-y)*NX v ].
Proof.
have [B [b [bp bb enter high]]] := aer_inward_gauge_derivative.
have first := norm_class_lower (leqnSn 1) reg.
have [C [c [cp [cc [_ bound]]]]] := @norm_class_one_local_lipschitz R X Y NX NY gx gy
  A f 0 origin ((@norm_class_firstP R X Y NX NY gx gy A f).1 first).
have [F [fn zero]] := norm_differential_bounded (@diff 0 origin).
pose L := Num.max 1 (Num.max C (B+F)).
pose a := Num.min 1 (Num.min b c).
have big : 1 <= L by rewrite /L le_max lexx.
have cl : C <= L by rewrite /L !le_max lexx orbT.
have fl : B+F <= L by rewrite /L !le_max lexx !orbT.
have bl := le_trans (ler_wpDr fn (lexx B)) fl.
have ap : 0 < a by rewrite /a !lt_min ltr01 bb cc.
have a1 : a <= 1 by rewrite /a ge_min lexx.
have ab : a <= b by rewrite /a !ge_min lexx orbT.
have ac : a <= c by rewrite /a !ge_min lexx !orbT.
exists L,a; split=> //.
- by move=> x nx; exact (enter x (lt_le_trans nx ab)).
- move=> x nx v.
  have n0 : NX 0 < b by rewrite (real_seminorm_zero gx.1).
  have le := high x 0 (lt_le_trans nx ab) n0 v; rewrite subr0 in le.
  have vn := real_seminorm_nonnegative gx.1 v.
  have be := ler_piMr (ltW bp) (le_trans (ltW nx) a1).
  have first0 := le_trans le (ler_wpM2r vn be).
  have hl := le_trans (real_seminorm_triangle gy.1 _ _) (lerD first0 (zero v)).
  by rewrite subrK -mulrDl in hl; exact (le_trans hl (ler_wpM2r vn fl)).
move=> x y nx ny.
have xy := real_seminorm_nonnegative gx.1 (x-y).
split.
- have le := bound x y; rewrite !subr0 in le.
  exact (le_trans (le (lt_le_trans nx ac) (lt_le_trans ny ac)) (ler_wpM2r xy cl)).
move=> v; exact (le_trans (high x y (lt_le_trans nx ab) (lt_le_trans ny ab) v)
  (ler_wpM2r (real_seminorm_nonnegative gx.1 v) (ler_wpM2r xy bl))).
Qed.
End InwardGaugeLipschitz.
