(** OpenAI (2026), Proposition 7.3. The limit of the derivatives through a prescribed finite order *)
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

From Federer Require Import NormRegularityBilinear ScalarVectorLeibnizBound.
From OpenAI2026aer Require Import GluedJet.
From Federer Require Import NormClassHigherUP NormUniformLimitClassZero
  InnerConvex NormSuccessorContractionBound NormBoundedBilinearUP NormUniformDifferentialLimit
  CompleteMetricUP ContinuousMultilinearBanach NormGeometricSeriesUniform.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GluedJetLimit.
Variables (R : realType) (X Y : lmodType R).
Variables (NX : X -> R) (NY : Y -> R).
Hypotheses (gx : is_real_norm NX) (gy : is_real_norm NY).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j X Y NX NY gx gy).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j X Y NX NY gx gy).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j X Y NX NY gx gy).
Local Notation law := (fun j => @ContinuousMultilinear.laws R j X Y NX NY gx gy).
Local Notation HD := (@has_norm_higher_differential R X Y NX Z ev ZN).
Local Notation fields := (@norm_class_higher_fields R X Y NX NY gx gy Z ev ZN law).
Local Notation gb i := (continuous_multilinear_norm_is_norm gy (law i)).
Variables (A : set X) (k : nat) (F : nat -> X -> Y).
Variables (D : nat -> forall i, X -> Z i) (G : forall i, X -> Z i).
Local Notation uniform i := (forall e : R, 0 < e -> exists n : nat, forall l, (n <= l)%N ->
  forall x, A x -> ZN i%N (D l i x-G i x) < e).
Hypotheses (convex : is_inner_convex A)
  (cf : forall n, norm_class gx gy A (F n) k)
  (hd : forall n i, (i <= k)%N -> forall x, A x -> HD A (F n) i x (D n i x))
  (cd : forall n i, (i <= k)%N -> norm_class_zero NX (ZN i) A (D n i))
  (limit : forall i, (i <= k)%N -> uniform i).


(** Source for [aer_glued_limit_step]: blueprint ce:center.
    Use the last-slot contraction of Federer (1969), 3.1.11,
    to convert uniform convergence of the next field into
    uniform convergence of the first differentials of this one. *)
Lemma aer_glued_limit_step i :
  (i < k)%N -> forall x, A x -> exists L : Hom X (Z i),
    has_norm_differential NX (ZN i) A (G i) x L /\
    forall u v, ev i u (L v) =
      ev i.+1 (multilinear_successor_arguments u v) (G i.+1 x).
Proof.
move=> ik.
have le := ltnW ik.
have [C [bc [bounded eval]]] := @continuous_multilinear_successor_contraction_unit_bound
  R i X Y NX NY gx Z ev ZN law.
pose T (w : Z i.+1) := @HomMap R X (Z i) (fun v => C w v)
  (introT (asboolP _) (bc.1.2 w)).
have diff n x (ax : A x) : has_norm_differential NX (ZN i) A (D n i) x (T (D n i.+1 x)).
  have [L [dl vl]] := norm_higher_differential_field_step_elim gx
    (@hd n i le) (@hd n i.+1 ik x ax).
  have same : L = T (D n i.+1 x).
    apply: hom_ext=> v; apply: (continuous_multilinear_extensional (law i))=> u.
    by rewrite vl; symmetry; exact (eval _ v u).
  by rewrite -same.
have bd x (_ : A x) : norm_bounded_linear NX (ZN i) (T (G i.+1 x)).
  exists (ZN i.+1 (G i.+1 x)); split; first exact (real_seminorm_nonnegative (gb i.+1).1 _).
  exact (bounded _).
have point x (ax : A x) e (ep : 0 < e) :
    exists n, forall l, (n <= l)%N -> ZN i (D l i x-G i x) < e.
  have [n close] := @limit i le e ep.
  by exists n=> l nl; exact (close l nl x ax).
have all e (ep : 0 < e) : exists n, forall l, (n <= l)%N -> forall x, A x ->
    forall v, ZN i ((T (D l i.+1 x)-T (G i.+1 x)) v) <= e*NX v.
  have [n close] := @limit i.+1 ik e ep.
  exists n=> l nl x ax v.
  change (is_true (ZN i (C (D l i.+1 x) v-C (G i.+1 x) v) <= e*NX v)).
  rewrite -(linB (bc.1.1 v)).
  exact (le_trans (bounded _ _) (ler_wpM2r (real_seminorm_nonnegative gx.1 v)
    (ltW (close l nl x ax)))).
have regular := @norm_uniform_differential_limit R X (Z i) NX (ZN i) gx (gb i) A
  (fun n => D n i) (fun n x => T (D n i.+1 x)) (G i) (fun x => T (G i.+1 x))
  convex diff bd point all.
move=> x ax; exists (T (G i.+1 x)); split; first exact (regular x ax).
exact (fun u v => eval _ v u).
Qed.

(** Source for [aer_glued_jet_limit]: blueprint ce:center,
    convergence of the comparison functions. Geometric bounds
    will give uniform convergence at every order needed here.
    The limit is recovered from the field of order zero. *)
Theorem aer_glued_jet_limit :
  exists f : X -> Y, norm_class gx gy A f k /\
    forall i, (i <= k)%N -> forall x, A x -> HD A f i x (G i x).
Proof.
pose value := ev 0%N [ffun _ => (0:X)].
pose f := fun x => value (G 0%N x).
have law0 n x (ax : A x) : value (D n 0%N x) = F n x :=
  (@hd n 0%N (leq0n _) x ax).2.
have regular : norm_class_zero NX NY A f.
  apply: (@norm_uniform_limit_class_zero R X Y NX NY gy A F f
    (fun n => norm_class_continuous (cf n)))=> e ep.
  have [n close] := @limit 0%N (leq0n _) e ep.
  exists n=> l nl x ax.
  by have := close l nl x ax; rewrite (continuous_multilinear_zero_norm gy (law 0%N))
    (linB (hom_linear value)) (law0 _ _ ax).
have actual i : (i <= k)%N -> forall x, A x -> HD A f i x (G i x).
  elim: i=> [|i ih] ik x ax; first by split.
  have [L [dl eval]] := @aer_glued_limit_step i ik x ax.
  exact (@norm_higher_differential_field_step R X Y NX NY gx gy Z ev ZN law
    A f i (G i) x L (G i.+1 x) (ih (ltnW ik)) dl eval).
exists f; split=> //.
split=> //; exists (G k); split; first exact (actual k (leqnn _)).
exact (@norm_uniform_limit_class_zero R X (Z k) NX (ZN k) (gb k) A
  (fun n => D n k) (G k) (fun n => @cd n k (leqnn _)) (@limit k (leqnn _))).
Qed.
End GluedJetLimit.
