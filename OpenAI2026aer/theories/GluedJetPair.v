(** OpenAI (2026), Proposition 7.3. The two derivatives used in the formula for the mean *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import TensorUP RealNormUP Hom Bilinear NormRegularity NormDifferentialUP
  NormClassOneUP NormDifferentialLocal NormDifferentialChain NormDifferentialLinear
  NormDifferentialDirectional NormDifferentialFiniteCalculus ProductInnerDifferential NormHigherDifferentialUP
  NormHigherDifferentialFields NormHigherDifferentialUnique NormCompactFunctionBound
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearZero
  ContinuousMultilinearNorm ContinuousMultilinearEvaluationBound
  ConcatenatedFamilies MultilinearArguments MultilinearSuccessorArguments
  NormMetric.
From Federer Require Import NormClassHigherFields NormRegularityOperations NormRegularityLocal
  NormHigherDifferentialLocal NormHigherDifferentialArithmetic NormHigherDifferentialConstant
  NormHigherDifferentialFiniteSums.

From Federer Require Import NormOperatorNormUP.
From OpenAI2026aer Require Import OperatorCalculus GluedJet.
From Federer Require Import NormDifferentialArithmetic NormDifferentialSubtraction.
From OpenAI2026aer Require Import GluedJetEvaluation GluedProduct.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJetPair.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation H := (Hom X Y).
Local Notation J := (Hom X H).
Local Notation jet := (@aer_glued_jet R X Y NX NY gx gy).
Variables (ON : H -> R) (OJ : J -> R).
Hypotheses (go : is_real_norm ON) (gj : is_real_norm OJ)
  (op : forall L, is_norm_operator_norm NX NY L (ON L))
  (oj : forall L, is_norm_operator_norm NX ON L (OJ L)).
Local Notation P := [the lmodType R of (H*J)%type].
Local Notation N := (@aer_glued_product_norm R H J ON OJ).
Local Notation GN := (@aer_glued_product_metric R H J ON OJ go gj).
Local Notation T := (Hom X J).


(** Source for [aer_glued_fields]: blueprint ce:center,
    eq:ce:geometry. The first and second differentials are
    continuously differentiable in operator norm. *)
Definition aer_glued_fields (A : set X) (f : X -> Y)
    (L : X -> H) (M : X -> J) (D : X -> T) :=
  [ /\ norm_class gx go A L 2%N, norm_class gx gj A M 1%N,
    (forall x, A x -> has_norm_differential NX NY A f x (L x)),
    (forall x, A x -> has_norm_differential NX ON A L x (M x)) &
    forall x, A x -> has_norm_differential NX OJ A M x (D x) ].

(** Source for [aer_glued_fields_exist]: blueprint ce:center,
    eq:ce:geometry. Differentiate twice in operator norm. *)
Lemma aer_glued_fields_exist (A : set X) f :
  norm_class gx gy A f 3%N ->
  exists L M D, aer_glued_fields A f L M D.
Proof.
move=> cf.
have [L [cl dl]] := @aer_derivative_field R X Y NX NY gx gy ON go op A f 2 cf.
have [M [cm dm]] := @aer_derivative_field R X H NX ON gx go OJ gj oj A L 1 cl.
have [D field] := (norm_class_firstP gx gj A M).1 cm.
exists L,M,D; split=> // x ax.
exact (norm_class_one_differential field ax).
Qed.

(** Source for [aer_glued_field_pair]: blueprint ce:center,
    eq:ce:geometry. The paired field is continuously differentiable. *)
Lemma aer_glued_field_pair (A : set X) f L M D :
  aer_glued_fields A f L M D ->
  norm_class gx GN A (fun x => (L x,M x)) 1%N /\
  forall x, A x -> has_norm_differential NX N A
    (fun z => (L z,M z)) x (product_pair_hom (M x) (D x)).
Proof.
move=> [cl cm _ dm dd]; split.
- exact (@aer_glued_product_class R H J ON OJ go gj X NX gx A L M 1
    (norm_class_lower (leqnSn 1) cl) cm).
move=> x ax; exact (@aer_glued_product_differential R H J ON OJ go gj X NX gx
  A L M x (M x) (D x) (dm _ ax) (dd _ ax)).
Qed.

(** Source for [aer_glued_field_difference]: blueprint ce:center,
    eq:ce:geometry. A difference of order r to the power p gives
    a difference of order r to the power p-3 for the paired field
    and its derivative. *)
Theorem aer_glued_field_difference (A B : set X) f L M D g L0 M0 D0 k r C a :
  aer_glued_fields A f L M D -> aer_glued_fields B g L0 M0 D0 ->
  (3 <= k)%N -> 0 < r <= 1 -> 0 <= C -> B `<=` A -> B a ->
  jet B (fun x => f x-g x) k r C ->
  N ((L a,M a)-(L0 a,M0 a)) <= 2*(C/r^+3) /\
  forall v, N (product_pair_hom (M a) (D a) v-product_pair_hom (M0 a) (D0 a) v)
    <= 2*(C/r^+3)*NX v.
Proof.
move=> [_ _ dl dm dd] [_ _ dl0 dm0 dd0] k3 /andP[rp r1] cp ba aa diff.
have i x (bx : B x) := norm_differential_interior (dl0 x bx).
have df x (bx : B x) := norm_differential_subtract gx gy
  (norm_differential_restrict ba (i _ bx) (dl _ (ba _ bx))) (dl0 _ bx).
have dL x (bx : B x) := norm_differential_subtract gx go
  (norm_differential_restrict ba (i _ bx) (dm _ (ba _ bx))) (dm0 _ bx).
have dM := norm_differential_subtract gx gj
  (norm_differential_restrict ba (i _ aa) (dd _ (ba _ aa))) (dd0 _ aa).
have [first second third] := @aer_glued_jet_evaluation R X Y NX NY gx gy ON OJ go gj
  op oj B (fun x => f x-g x) k r C (fun x => L x-L0 x) (fun x => M x-M0 x)
  a _ k3 rp cp diff df dL aa dM.
have step j : C/r^+j <= C/r^+j.+1.
  rewrite exprSr invfM mulrA ler_pdivlMr //.
  exact (ler_piMr (divr_ge0 cp (exprn_ge0 _ (ltW rp))) r1).
have high : OJ (M a-M0 a) <= C/r^+3 := le_trans second (step 2).
split.
- have low := le_trans (step 1) (step 2); rewrite expr1 in low.
  change (is_true (ON (L a-L0 a)+OJ (M a-M0 a) <= 2*(C/r^+3))).
  by rewrite mulr_natl mulr2n; exact (lerD (le_trans first low) high).
move=> v; rewrite !product_pair_homE.
change (is_true (ON (M a v-M0 a v)+OJ (D a v-D0 a v) <= 2*(C/r^+3)*NX v)).
have le := le_trans (norm_operator_bound (oj (M a-M0 a)) v)
  (ler_wpM2r (real_seminorm_nonnegative gx.1 _) high).
have hi := third v.
rewrite (linB (hom_eval_linear _)) in le hi.
by rewrite -mulrA mulr_natl mulr2n; exact (lerD le hi).
Qed.
End GluedJetPair.
