(** OpenAI (2026), Proposition 7.4. Evaluation and pointwise operations on paths. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra ring.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  NormMetricContinuity NormMetricScaleContinuity TopologicalProductMaps
  RealMetricBackground MetricSubsetBackground CompactMetricSubset
  CompactSupportFunctionUP UniformFunctionNormUP UniformFunctionNorm UniformFunctionNormLaws
  Hom Bilinear NormDifferentialUP NormBoundedLinearTopology.
From Federer Require Import CompleteMetricUP MetricCauchyImages.
From OpenAI2026aer Require Import InwardPath.
From Federer Require Import NormBoundedBilinearUP BoundedBilinearContinuity
  ContinuousOperatorUP NormOperatorNormUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathLinear.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).


(** Source for [aer_inward_path_eval]: blueprint ce:weights. *)
Definition aer_inward_path_eval (t : T) : Hom P X :=
  @HomMap R P X (fun f => ev f t)
    (introT (asboolP _) (@aer_inward_path_linear R X NX gx t)).

(** Source for [aer_inward_path_eval_bound]: blueprint ce:weights. *)
Lemma aer_inward_path_eval_bound t :
  norm_bounded_linear N NX (aer_inward_path_eval t).
Proof.
exists 1; split; first exact: ler01.
move=> f; rewrite mul1r; exact (@aer_inward_path_bound R X NX gx f t).
Qed.

(** Source for [aer_inward_path_const]: blueprint ce:weights. *)
Definition aer_inward_path_const (x : X) :=
  @aer_inward_path_of R X NX gx (fun _ => x)
    (@cst_continuous T (real_norm_metric_space gx) x).

(** Source for [aer_inward_path_const_linear]: blueprint ce:weights. *)
Lemma aer_inward_path_const_linear : linear aer_inward_path_const.
Proof.
move=> c x y; apply: aer_inward_path_ext=> t.
by rewrite aer_inward_path_add aer_inward_path_scale.
Qed.

(** Source for [aer_inward_path_inclusion]: blueprint ce:weights.
    Regard the prescribed initial velocity as a constant path. *)
Definition aer_inward_path_inclusion : Hom X P :=
  @HomMap R X P aer_inward_path_const (introT (asboolP _) aer_inward_path_const_linear).

(** Source for [aer_inward_path_inclusion_bound]: blueprint ce:weights. *)
Lemma aer_inward_path_inclusion_bound :
  norm_bounded_linear NX N aer_inward_path_inclusion.
Proof.
exists 1; split; first exact: ler01.
move=> x; rewrite mul1r; apply: aer_inward_path_least=> t; exact: lexx.
Qed.

Variables (Y Z : lmodType R) (NY : Y -> R) (NZ : Z -> R)
  (gy : is_real_norm NY) (gz : is_real_norm NZ).
Local Notation Q := (aer_inward_path gy).
Local Notation L := (aer_inward_path gz).
Local Notation M := (@aer_inward_path_norm R Y NY gy).
Local Notation O := (@aer_inward_path_norm R Z NZ gz).
Local Notation ey := (@aer_inward_path_at R Y NY gy).
Local Notation ez := (@aer_inward_path_at R Z NZ gz).
Variable B : X -> Y -> Z.
Hypothesis bound : norm_bounded_bilinear NX NY NZ B.

(** Source for [aer_inward_path_product]: blueprint ce:weights. *)
Definition aer_inward_path_product (f : P) (g : Q) : L :=
  @aer_inward_path_of R Z NZ gz (fun t => B (ev f t) (ey g t))
    (@bounded_bilinear_continuous_factors R X Y Z NX NY NZ gx gy gz B bound T
      (ev f) (ey g) (@aer_inward_path_continuous R X NX gx f)
      (@aer_inward_path_continuous R Y NY gy g)).
Local Notation prod := aer_inward_path_product.

(** Source for [aer_inward_path_productE]: blueprint ce:weights. *)
Lemma aer_inward_path_productE f g t : ez (prod f g) t = B (ev f t) (ey g t).
Proof. by []. Qed.

(** Source for [aer_inward_path_product_bound]: blueprint ce:weights.
    A pointwise bilinear operation has the same bound on paths. *)
Lemma aer_inward_path_product_bound c :
  0 <= c -> (forall x y, NZ (B x y) <= c*(NX x*NY y)) ->
  forall f g, O (prod f g) <= c*(N f*M g).
Proof.
move=> cn cap f g.
apply: aer_inward_path_least=> t; rewrite aer_inward_path_productE.
apply: (le_trans (cap _ _)); apply: (ler_wpM2l cn).
exact (ler_pM (real_seminorm_nonnegative gx.1 _) (real_seminorm_nonnegative gy.1 _)
  (aer_inward_path_bound f t) (aer_inward_path_bound g t)).
Qed.

(** Source for [aer_inward_path_bilinear]: blueprint ce:weights. *)
Theorem aer_inward_path_bilinear : norm_bounded_bilinear N M O prod.
Proof.
have [bil [c [cn cap]]] := bound.
split; last by exists c; split=> //; exact (aer_inward_path_product_bound cn cap).
split.
- move=> g a f h; apply: aer_inward_path_ext=> t.
  rewrite !aer_inward_path_add !aer_inward_path_scale !aer_inward_path_productE.
  exact (bil.1 _ a _ _).
move=> f a g h; apply: aer_inward_path_ext=> t.
rewrite !aer_inward_path_add !aer_inward_path_scale !aer_inward_path_productE.
exact (bil.2 _ a _ _).
Qed.
End InwardPathLinear.
