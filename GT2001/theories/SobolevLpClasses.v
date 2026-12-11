(** Gilbarg and Trudinger (2001), §7.5, pp. 153–154.
    The scalar Lebesgue space as a Banach space of classes of
    the total measurable representatives used in the Sobolev definitions. *)
From mathcomp Require Import all_boot all_order all_algebra generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import ModuleQuotient SubspaceCarrier RealNormUP NormMetric
  CompleteMetricUP MeasureUP MeasureAlmostUP MeasureAlmostBasic TotalScalarLpUP
  TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality TotalScalarLpZeroCriterion TotalScalarLpLattice
  TotalScalarLpClosure FunctionLatticeSeminormUP ExtendedRealOrderLimit.
From GT2001 Require Import SobolevLpComplete.
From GT2001 Require Import SobolevNormQuotient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section SobolevLpClasses.
Variables (R : realType) (T : choiceType) (mu : set T -> \bar R) (p : R).
Hypotheses (hm : is_measure mu) (hp : 1 <= p).
Local Notation F := [the lmodType R of T -> R^o].
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Definition gt_7_5_lp_subspace : @subspace R F :=
  @Subspace R F L (@total_scalar_lp_zero R T mu hm p%:E ltac:(by rewrite lee_fin))
    (fun f g hf hg => @total_scalar_lp_add R T mu hm p%:E f g hf hg)
    (fun a f hf => @total_scalar_lp_scale R T mu hm p%:E a f hf).

Lemma gt_7_5_lp_subspaceE (f : F) : gt_7_5_lp_subspace f <-> L f.
Proof. done. Qed.

Local Notation E := (subspace_space gt_7_5_lp_subspace).
Local Notation value := (@subspace_val R F gt_7_5_lp_subspace).
Local Notation lift f hf := (@subspace_lift R F gt_7_5_lp_subspace f hf).
Local Notation norm := (fun f : E => N (value f)).

Lemma gt_7_5_lp_representative_seminorm : is_real_seminorm norm.
Proof.
have h := @finite_total_scalar_lp_norm_laws R T mu hm p%:E.
have hL (f : E) : L (value f) := (gt_7_5_lp_subspaceE _).1 (subspace_valP f).
constructor.
- move=> f; exact: (@function_seminorm_nonnegative R T L N h (value f) (hL f)).
- move=> a f; rewrite linearZ /=.
  exact: (@function_seminorm_scale R T L N h a (value f) (hL f)).
move=> f g; rewrite linearD /=.
exact: (@function_seminorm_triangle R T L N h (value f) (value g) (hL f) (hL g)).
Qed.

Local Notation hN := gt_7_5_lp_representative_seminorm.
Local Notation kernel := (@gt_7_5_seminorm_kernel R E norm hN).
Definition gt_7_5_lp_classes : lmodType R := [the lmodType R of module_quotient kernel].
Local Notation Q := gt_7_5_lp_classes.
Local Notation proj := (@quotient_projection R E kernel).

Definition gt_7_5_lp_class (f : T -> R) (hf : L f) : Q := proj (lift f hf).
Definition gt_7_5_lp_class_value (q : Q) : T -> R := value (repr q).
Lemma gt_7_5_lp_class_value_lp q : L (gt_7_5_lp_class_value q).
Proof. exact: (gt_7_5_lp_subspaceE _).1 (subspace_valP (repr q)). Qed.

Lemma gt_7_5_lp_classK q : gt_7_5_lp_class (gt_7_5_lp_class_value_lp q)=q.
Proof.
rewrite /gt_7_5_lp_class /gt_7_5_lp_class_value.
have e : lift (value (repr q)) (gt_7_5_lp_class_value_lp q)=repr q.
  by apply: subspace_val_injective; rewrite subspace_liftE.
by rewrite e quotient_projection_surjective.
Qed.

Definition gt_7_5_lp_class_norm : Q -> R := @gt_7_5_quotient_norm R E norm hN.
Lemma gt_7_5_lp_class_norm_laws : is_real_norm gt_7_5_lp_class_norm.
Proof. exact: gt_7_5_quotient_norm_is_norm. Qed.

Lemma gt_7_5_lp_class_normE (f : T -> R) (hf : L f) :
  gt_7_5_lp_class_norm (gt_7_5_lp_class hf)=N f.
Proof. by rewrite /gt_7_5_lp_class_norm /gt_7_5_lp_class gt_7_5_quotient_norm_projection subspace_liftE. Qed.

Lemma gt_7_5_lp_class_eq (f g : T -> R) (hf : L f) (hg : L g) :
  gt_7_5_lp_class hf=gt_7_5_lp_class hg <->
  measure_almost_everywhere mu [set x | f x=g x].
Proof.
rewrite /gt_7_5_lp_class quotient_projection_eq.
change (N (value (lift f hf-lift g hg))=0 <-> measure_almost_everywhere mu [set x | f x=g x]).
change (N (fun x => f x-g x)=0 <-> measure_almost_everywhere mu [set x | f x=g x]).
have hDiff := @total_scalar_lp_subtract R T mu hm p%:E f g hf hg.
have e := @finite_total_scalar_lp_norm_exact R T mu hm p%:E _ hDiff.
split.
- move=> h; rewrite h in e.
  have hz := (@total_scalar_lp_zero_norm_iff R T mu hm p%:E _ hDiff).1 (esym e).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hz)=> x hx.
  exact: subr0_eq hx.
move=> h.
have hz : measure_almost_everywhere mu [set x | f x-g x=0].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ h)=> x hx.
  change (f x-g x=0).
  by rewrite hx subrr.
apply: EFin_inj.
by rewrite e (total_scalar_lp_almost_zero_norm hm hDiff hz).
Qed.

Theorem gt_7_5_lp_class_complete : is_complete_metric_space
    (real_norm_metric_space gt_7_5_lp_class_norm_laws).
Proof.
apply: (@gt_7_5_quotient_norm_complete R E norm hN)=> v hC.
have [f [hf hLim]] := @gt_7_5_total_scalar_lp_complete R T mu hm p hp
  (fun j => value (v j)) (fun j => (gt_7_5_lp_subspaceE _).1 (subspace_valP (v j))) hC.
exists (lift f hf)=> eps he.
have [j hj] := hLim.2 eps%:E ltac:(by rewrite lte_fin).
exists j=> i hi.
change (N (fun x => value (v i) x-f x) < eps).
by move: (hj i hi); rewrite lte_fin.
Qed.
End SobolevLpClasses.
