(** OpenAI (2026), Lemma 8.1. The higher differentials of the translated charts. *)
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
From OpenAI2026aer Require Import InwardAffine.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardHigher.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation c := (6/5:R).
Variables (A : set X) (f : X -> Y).


(** Source for [aer_inward_derivatives]: blueprint eq:sx:signed:derivatives.
    The norm is the multilinear operator norm of the actual
    differential on the given domain. *)
Definition aer_inward_derivatives (J : nat) (k : R) :=
  forall i, (2 <= i <= J)%N -> forall x d, HD A f i x d -> ZN i d <= k^+i.-1.

Variables (z : X) (P : Hom X X).
Local Notation T := (aer_inward_affine z P).
Variable B : set X.
Hypotheses (stretch : forall v, NX (P v) <= c*NX v)
  (into : forall x, B x -> A (T x)).
Local Notation g := (fun x => f (T x)).
Local Notation move0 i u := ([ffun j : 'I_i => P (u j)]).

(** Source for [aer_inward_higher_value]: blueprint eq:sx:signed:derivatives.
    Evaluate the higher differential of the composite. At each
    step differentiate the preceding identity with the earlier
    directions fixed. The last direction gains one factor P. *)
Lemma aer_inward_higher_value i (F G : X -> Z i) :
  (forall x, A x -> HD A f i x (F x)) ->
  (forall x, B x -> HD B g i x (G x)) ->
  forall x, B x -> forall u : {ffun 'I_i -> X},
    ev i u (G x) = ev i (move0 i u) (F (T x)).
Proof.
elim: i F G=> [F G first second x bx u|i ih F G first second x bx v].
- rewrite (zero_arity_arguments_unique u [ffun _ => (0:X)]).
  rewrite (zero_arity_arguments_unique (move0 0 [ffun _ => (0:X)]) [ffun _ => (0:X)]).
  by rewrite (second x bx).2 (first _ (@into x bx)).2.
have [u [y ->]] := multilinear_successor_arguments_surjective v.
have [F0 hf] := norm_higher_differential_field_previous gx gy law first.
have [G0 hg] := norm_higher_differential_field_previous gx gy law second.
have [DF [df vf]] := norm_higher_differential_field_step_elim gx hf (first _ (@into x bx)).
have [DG [dg vg]] := norm_higher_differential_field_step_elim gx hg (second x bx).
have dt := @aer_inward_affine_differential R X NX gx P z x stretch.
have dt0 := norm_differential_restrict (fun _ _ => I) (norm_differential_interior dg) dt.
have comp := @norm_differential_compose_on R X X (Z i) NX NX (ZN i) gx gx
  (continuous_multilinear_norm_is_norm gy (law i)) B A T F0 x P DF into dt0 df.
have left := norm_differential_postcompose gx dg
  (continuous_multilinear_evaluation_bounded gx (law i) u).
have right := norm_differential_postcompose gx comp
  (continuous_multilinear_evaluation_bounded gx (law i) (move0 i u)).
have same a (ba : B a) := ih F0 G0 hf hg a ba u.
have eqn := norm_differential_unique gx gy
  (norm_differential_domain_agreement gx same left) right.
have dir := congr1 (fun D : Hom X Y => D y) eqn.
have tuple : move0 i.+1 (multilinear_successor_arguments u y) =
    multilinear_successor_arguments (move0 i u) (P y).
  apply/ffunP=> j.
  rewrite /multilinear_successor_arguments /multilinear_arguments_cast
    /multilinear_arguments_join !ffunE.
  by case: (split_ordP (cast_ord (esym (addn1 i)) j))=> a ->;
    rewrite ?concatenate_family_l ?concatenate_family_r !ffunE.
by rewrite tuple; rewrite !hom_compE vg vf in dir.
Qed.

(** Source for [aer_inward_higher_norm]: blueprint eq:sx:signed:derivatives.
    Use the homogeneous product bound in each of the directions. *)
Lemma aer_inward_higher_norm i (F G : X -> Z i) :
  (forall x, A x -> HD A f i x (F x)) ->
  (forall x, B x -> HD B g i x (G x)) ->
  forall x, B x -> ZN i (G x) <= ZN i (F (T x))*c^+i.
Proof.
move=> first second x bx.
have orig := continuous_multilinear_norm_laws (law i) (F (T x)).
have nn := multilinear_operator_nonnegative orig.
apply: (multilinear_operator_least (continuous_multilinear_norm_laws (law i) (G x))).
- by apply: (mulr_ge0 nn); apply: exprn_ge0; lra.
move=> u.
rewrite (@aer_inward_higher_value i F G first second x bx u).
apply: (le_trans (multilinear_operator_bound orig _)).
rewrite -mulrA; apply: (ler_wpM2l nn).
have eqn : (\prod_(j < i) (c*NX (u j))) = c^+i*(\prod_(j < i) NX (u j)).
  by rewrite big_split /= prodr_const card_ord.
rewrite -eqn; apply: ler_prod=> j _.
by rewrite ffunE (real_seminorm_nonnegative gx.1 _) stretch.
Qed.
End InwardHigher.

Section InwardHigherUniform.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation c := (6/5:R).
Variables (A : set X) (f : X -> Y).
Variables (K : set X) (J : nat).
Hypotheses (ck : compact [set x : real_norm_metric_space gx | K x])
  (ka : K `<=` A) (smooth : norm_class gx gy A f J).

(** Source for [aer_inward_higher_uniform]: blueprint eq:sx:signed:derivatives.
    On a compact patch bound all the differentials through
    order J. Include the cost of the linear changes of chart
    in the constant. *)
Lemma aer_inward_higher_uniform :
  exists M : R, 1 <= M /\ forall i, (i <= J)%N ->
    forall x d, K x -> HD A f i x d -> ZN i d*c^+i <= M.
Proof.
have each i (ij : (i <= J)%N) : exists M : R, 0 <= M /\
    forall x d, K x -> HD A f i x d -> ZN i d*c^+i <= M.
  have [_ [F [df cf]]] := norm_class_lower ij smooth.
  have [M [mp high]] := @norm_class_zero_compact_bounded R X (Z i) NX (ZN i) gx
    (continuous_multilinear_norm_is_norm gy (law i)) A K F ck ka cf.
  have nn : 0 <= c^+i by apply: exprn_ge0; lra.
  exists (M*c^+i); split; first exact (mulr_ge0 (ltW mp) nn).
  move=> x d kx hd.
  rewrite (norm_higher_differential_unique gx gy law hd (df x (@ka x kx))).
  exact (ler_wpM2r nn (high x kx)).
suff step j : (j <= J)%N -> exists M : R, 1 <= M /\ forall i, (i <= j)%N ->
    forall x d, K x -> HD A f i x d -> ZN i d*c^+i <= M.
  exact (step J (leqnn _)).
elim: j=> [le|j ih le].
- have [M [mn high]] := each _ le.
  exists (1+M); split; first by lra.
  move=> i; rewrite leqn0=> /eqP -> x d kx hd.
  by apply: (le_trans (high x d kx hd)); rewrite lerDr.
have [M [mp high]] := ih (leq_trans (leqnSn _) le).
have [N [nn next]] := each _ le.
exists (M+N); split; first by lra.
move=> i ij x d kx hd.
case: (ltnP j i)=> ji.
- have same : i = j.+1 by apply/eqP; rewrite eqn_leq ij ji.
  subst i; by apply: (le_trans (next x d kx hd)); rewrite lerDr; lra.
by apply: (le_trans (high i ji x d kx hd)); rewrite lerDl.
Qed.

(** Source for [aer_inward_shifted_bounds]: blueprint eq:sx:signed:derivatives.
    The order J is fixed before the choice of the constant.
    Every sufficiently large constant works for every cell. *)
Theorem aer_inward_shifted_bounds :
  exists M : R, 1 <= M /\ forall k : R, M <= k ->
    forall (z : X) (P : Hom X X) (B : set X),
      (forall v, NX (P v) <= c*NX v) ->
      (forall x, B x -> K (aer_inward_affine z P x)) ->
      norm_class gx gy B (fun x => f (aer_inward_affine z P x)) J ->
      @aer_inward_derivatives R X Y NX NY gx gy B
        (fun x => f (aer_inward_affine z P x)) J k.
Proof.
have [M [mp high]] := aer_inward_higher_uniform.
exists M; split=> // k mk z P B stretch inside reg i /andP[lo ij] x d hd.
have [_ [F [df _]]] := norm_class_lower ij smooth.
have [_ [G [dg _]]] := norm_class_lower ij reg.
have bx : B x := norm_higher_differential_domain gx hd.
rewrite (norm_higher_differential_unique gx gy law hd (dg _ bx)).
have le := @aer_inward_higher_norm R X Y NX NY gx gy A f z P B stretch
  (fun t bt => @ka _ (inside _ bt)) i F G df dg x bx.
apply: (le_trans le).
have kx := inside x bx.
apply: (le_trans (high i ij _ _ kx (df _ (@ka _ kx)))).
apply: (le_trans mk).
have k1 := le_trans mp mk.
clear le df dg hd ij F G d.
case: i lo=> [//|i] /=.
case: i=> [//|i] _; rewrite exprS.
exact (ler_peMr (le_trans ler01 k1) (exprn_ege1 i k1)).
Qed.
End InwardHigherUniform.
