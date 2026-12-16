(** OpenAI (2026), Proposition 7.4. An operator acting pointwise on paths. *)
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
From OpenAI2026aer Require Import InwardPathLinear.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InwardPathOperator.
Variables (R : realType) (X : lmodType R) (NX : X -> R) (gx : is_real_norm NX).
Local Notation T := (metric_subset (@aer_inward_unit_interval R)).
Local Notation P := (aer_inward_path gx).
Local Notation N := (@aer_inward_path_norm R X NX gx).
Local Notation G := (aer_inward_path_normed gx).
Local Notation ev := (@aer_inward_path_at R X NX gx).
Variables (Y Z : lmodType R) (NY : Y -> R) (NZ : Z -> R)
  (gy : is_real_norm NY) (gz : is_real_norm NZ).
Local Notation Q := (aer_inward_path gy).
Local Notation L := (aer_inward_path gz).
Local Notation M := (@aer_inward_path_norm R Y NY gy).
Local Notation O := (@aer_inward_path_norm R Z NZ gz).
Local Notation ey := (@aer_inward_path_at R Y NY gy).
Local Notation ez := (@aer_inward_path_at R Z NZ gz).
Variables (A : Hom Z (Hom X Y)) (W : lmodType R)
  (NW : W -> R) (D : Hom W (Hom P Q)).
Hypotheses (space : is_continuous_operator_space NX NY A NZ)
  (path_space : is_continuous_operator_space N M D NW).
Local Notation B := (fun z x => A z x).


(** Source for [aer_inward_path_action]: blueprint ce:weights.
    The norm of the evaluation pairing is at most one. *)
Lemma aer_inward_path_action : norm_bounded_bilinear NZ NX NY B.
Proof.
split.
- split; last by move=> z; exact (hom_linear (A z)).
  move=> x a z w; by rewrite (hom_linear A) hom_addE hom_scaleE.
exists 1; split; first exact: ler01.
move=> z x; rewrite mul1r.
exact (norm_operator_bound (continuous_operator_norm_laws space z) x).
Qed.

Local Notation prod := (@aer_inward_path_product R Z NZ gz X Y NX NY gx gy B
  aer_inward_path_action).

(** Source for [aer_inward_path_operator]: blueprint ce:weights.
    A continuous path of bounded linear maps induces a bounded
    linear map between spaces of continuous paths. The dependence
    on the first path is itself bounded and linear. *)
Theorem aer_inward_path_operator :
  exists F : Hom L W, norm_bounded_linear O NW F /\
    forall f u t, ey (D (F f) u) t = A (ez f t) (ev u t).
Proof.
have act := @aer_inward_path_bilinear R Z NZ gz X Y NX NY gx gy B aer_inward_path_action.
pose J (f : L) : Hom P Q := @HomMap R P Q (prod f) (introT (asboolP _) (act.1.2 f)).
have cap f u : M (J f u) <= O f*N u.
  apply: aer_inward_path_least=> t.
  change (is_true (NY (A (ez f t) (ev u t)) <= O f*N u)).
  apply: (le_trans (norm_operator_bound (continuous_operator_norm_laws space _) _)).
  exact (ler_pM (real_seminorm_nonnegative gz.1 _) (real_seminorm_nonnegative gx.1 _)
    (aer_inward_path_bound f t) (aer_inward_path_bound u t)).
have bounded f : norm_bounded_linear N M (J f).
  exists (O f); split; last exact (cap f).
  exact (real_seminorm_nonnegative (aer_inward_path_normed gz).1 f).
have [F same] := choice (fun f => continuous_operator_surjective path_space (bounded f)).
have lin : linear F.
  move=> a f g; apply: (continuous_operator_injective path_space).
  rewrite (hom_linear D) !same; apply: hom_ext=> u.
  rewrite hom_addE hom_scaleE; exact (act.1.1 u a f g).
exists (@HomMap R L W F (introT (asboolP _) lin)).
split; last first.
- move=> f u t; change (ey (D (F f) u) t = A (ez f t) (ev u t)).
  by rewrite (same f).
exists 1; split; first exact: ler01.
move=> f; rewrite mul1r.
apply: (norm_operator_least (continuous_operator_norm_laws path_space (F f)));
  first exact (real_seminorm_nonnegative (aer_inward_path_normed gz).1 f).
by rewrite (same f); exact (cap f).
Qed.
End InwardPathOperator.
