(** MK2, Lemma 6.11, p. 18. Realise the Lp target of the
    signed Dirichlet density using vector representatives and
    their Euclidean lengths. The quotient identifies null differences. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerNormInequalities
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions InnerMetric
  ModuleQuotient SubspaceCarrier MeasureUP MeasureAlmostUP MeasureAlmostBasic
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm
  TotalScalarLpAlmostEquality TotalScalarLpZeroCriterion FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevGradientLength.
From GT2001 Require Import SobolevNormQuotient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletLoadSpace.
Variables (R : realType) (E : choiceType) (k : nat) (mu : set E -> \bar R) (p : R).
Hypotheses (hm : is_measure mu) (hp : 1 <= p).
Local Notation Y := (R_n R k).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation len f := (fun x : E => NY (f x)).

Definition mk2_6_11_load_coordinates (v : F) := forall j, L (fun x => v x j).
Lemma mk2_6_11_load_coordinates_zero : mk2_6_11_load_coordinates 0.
Proof.
move=> j.
have e : (fun x : E => (0:F) x j) = fun _ => 0.
  by apply: funext=> x; rewrite ffunE.
rewrite e; exact: (@total_scalar_lp_zero R E mu hm p%:E ltac:(by rewrite lee_fin)).
Qed.
Lemma mk2_6_11_load_coordinates_add v w :
  mk2_6_11_load_coordinates v -> mk2_6_11_load_coordinates w -> mk2_6_11_load_coordinates (v+w).
Proof.
move=> hv hw j.
have e : (fun x : E => (v+w) x j) = (fun x => v x j+w x j).
  by apply: funext=> x; rewrite ffunE.
rewrite e; exact: (@total_scalar_lp_add R E mu hm p%:E _ _ (hv j) (hw j)).
Qed.
Lemma mk2_6_11_load_coordinates_scale c v :
  mk2_6_11_load_coordinates v -> mk2_6_11_load_coordinates (c*:v).
Proof.
move=> hv j.
have e : (fun x : E => (c*:v) x j) = (fun x => c*v x j).
  by apply: funext=> x; rewrite ffunE.
rewrite e; exact: (@total_scalar_lp_scale R E mu hm p%:E c _ (hv j)).
Qed.
Definition mk2_6_11_load_subspace : @subspace R F :=
  @Subspace R F mk2_6_11_load_coordinates mk2_6_11_load_coordinates_zero
    mk2_6_11_load_coordinates_add mk2_6_11_load_coordinates_scale.

Local Notation W := (subspace_space mk2_6_11_load_subspace).
Local Notation value := (@subspace_val R F mk2_6_11_load_subspace).
Local Notation lift v hv := (@subspace_lift R F mk2_6_11_load_subspace v hv).
Local Notation norm := (fun v : W => N (len (value v))).
Local Lemma mk2_6_11_load_length_lp (v : W) : L (len (value v)).
Proof.
apply: (@gt_sobolev_gradient_length_lp R E k mu hm p hp).
exact: (@subspace_valP R F mk2_6_11_load_subspace v).
Qed.
Lemma mk2_6_11_load_seminorm : is_real_seminorm norm.
Proof.
have h := @finite_total_scalar_lp_norm_laws R E mu hm p%:E.
constructor.
- move=> v; exact: (@function_seminorm_nonnegative R E L N h _ (mk2_6_11_load_length_lp v)).
- move=> a v.
  have e : len (value (a*:v)) = (fun x => `|a|*NY (value v x)).
    by apply: funext=> x; rewrite linearZ /= inner_normZ.
  rewrite e (@function_seminorm_scale R E L N h _ _ (mk2_6_11_load_length_lp v)) normr_id.
  reflexivity.
move=> v w.
have hV := mk2_6_11_load_length_lp v.
have hW := mk2_6_11_load_length_lp w.
have hVW := mk2_6_11_load_length_lp (v+w).
have hS := @total_scalar_lp_add R E mu hm p%:E _ _ hV hW.
apply: le_trans _ (@function_seminorm_triangle R E L N h _ _ hV hW).
apply: (@finite_total_scalar_lp_norm_order R E mu hm p%:E _ _ hVW hS)=> x.
rewrite linearD /=.
rewrite (ger0_norm (inner_norm_nonnegative hY _)).
rewrite (ger0_norm (addr_ge0 (inner_norm_nonnegative hY _) (inner_norm_nonnegative hY _))).
exact: inner_norm_triangle.
Qed.

Local Notation hN := mk2_6_11_load_seminorm.
Local Notation kernel := (@gt_7_5_seminorm_kernel R W norm hN).
Definition mk2_6_11_load_space : lmodType R := [the lmodType R of module_quotient kernel].
Local Notation Q := mk2_6_11_load_space.
Local Notation proj := (@quotient_projection R W kernel).
Definition mk2_6_11_load_class v (hv : mk2_6_11_load_coordinates v) : Q := proj (lift v hv).
Definition mk2_6_11_load_norm : Q -> R := @gt_7_5_quotient_norm R W norm hN.
Lemma mk2_6_11_load_norm_laws : is_real_norm mk2_6_11_load_norm.
Proof. exact: gt_7_5_quotient_norm_is_norm. Qed.
Lemma mk2_6_11_load_normE v (hv : mk2_6_11_load_coordinates v) :
  mk2_6_11_load_norm (mk2_6_11_load_class hv) = N (len v).
Proof. by rewrite /mk2_6_11_load_class /mk2_6_11_load_norm gt_7_5_quotient_norm_projection subspace_liftE. Qed.
Lemma mk2_6_11_load_class_eq v w (hv : mk2_6_11_load_coordinates v) (hw : mk2_6_11_load_coordinates w) :
  mk2_6_11_load_class hv=mk2_6_11_load_class hw <-> measure_almost_everywhere mu [set x | v x=w x].
Proof.
rewrite /mk2_6_11_load_class quotient_projection_eq.
change (norm (lift v hv-lift w hw)=0 <-> measure_almost_everywhere mu [set x | v x=w x]).
have hL := mk2_6_11_load_length_lp (lift v hv-lift w hw).
have h0 := @finite_total_scalar_lp_norm_exact R E mu hm p%:E _ hL.
split.
- move=> h; rewrite h in h0.
  have hAE := (@total_scalar_lp_zero_norm_iff R E mu hm p%:E _ hL).1 (esym h0).
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  change (NY (v x-w x)=0) in hx.
  apply: subr0_eq.
  by move/eqP: hx; rewrite inner_norm_eq0=> /eqP.
move=> hAE.
have hz : measure_almost_everywhere mu [set x | NY (value (lift v hv-lift w hw) x)=0].
  apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAE)=> x hx.
  change (NY (v x-w x)=0).
  by rewrite hx subrr inner_norm0.
apply: EFin_inj.
by rewrite h0 (total_scalar_lp_almost_zero_norm hm hL hz).
Qed.
Definition mk2_6_11_load_value (q : Q) : F := value (repr q).
Lemma mk2_6_11_load_value_coordinates q : mk2_6_11_load_coordinates (mk2_6_11_load_value q).
Proof. exact: (@subspace_valP R F mk2_6_11_load_subspace (repr q)). Qed.
Lemma mk2_6_11_load_classK q : mk2_6_11_load_class (mk2_6_11_load_value_coordinates q)=q.
Proof.
have e : lift (mk2_6_11_load_value q) (mk2_6_11_load_value_coordinates q)=repr q.
  by apply: subspace_val_injective; rewrite subspace_liftE.
by rewrite /mk2_6_11_load_class e quotient_projection_surjective.
Qed.
Lemma mk2_6_11_load_class_affine c v w (hv : mk2_6_11_load_coordinates v)
    (hw : mk2_6_11_load_coordinates w) (h : mk2_6_11_load_coordinates (c*:v+w)) :
  mk2_6_11_load_class h = c*:mk2_6_11_load_class hv+mk2_6_11_load_class hw.
Proof.
rewrite /mk2_6_11_load_class -linearP /=.
congr proj.
apply: subspace_val_injective.
change ((c*:v+w : F)=c*:v+w).
reflexivity.
Qed.
End DirichletLoadSpace.
