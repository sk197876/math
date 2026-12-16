(** MK2, Lemma 6.11. The coordinate formula for a signed
    Dirichlet density descends to a linear operator on the
    Sobolev classes. The pointwise formula preserves equality
    on a common set of full measure for the finitely many jets. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpZeroCriterion
  FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevNormQuotient.
From MK2 Require Import DirichletSobolevSpace DirichletLoadSpace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletLoadOperator.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set E)).
Hypothesis hMass : mu setT=mass%:E.
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp hMass0 hMass).
Local Notation W := (subspace_space S).
Local Notation value := (@subspace_val R V S).
Local Notation ws := (@mk2_6_11_sobolev_representative_norm R m k U hU p mass hp hMass0 hMass).
Local Notation hws := (@mk2_6_11_sobolev_representative_norm_laws R m k U hU p mass hp hMass0 hMass).
Local Notation nKer := (@gt_7_5_seminorm_kernel R W ws hws).
Local Notation Domain := (@mk2_6_11_sobolev_space R m k U hU p mass hp hMass0 hMass).
Local Notation Range := (@mk2_6_11_load_space R E k mu p hm (ltW hp)).
Local Notation cod := (@mk2_6_11_load_coordinates R E k mu p).
Local Notation proj := (@quotient_projection R W nKer).
Local Notation lc v hv := (@mk2_6_11_load_class R E k mu p hm (ltW hp) v hv).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).

Variable B : Hom V F.
Hypotheses (hB : forall v, S v -> cod (B v))
  (hLocal : forall v w x, (forall j, v j x=w j x) -> B v x=B w x).

Local Notation Sy := (@mk2_6_11_load_subspace R E k mu p hm (ltW hp)).
Local Notation Wy := (subspace_space Sy).
Local Notation Ny := (fun z : Wy => N (fun x => inner_norm (@euclidean_inner_productP R k) (subspace_val z x))).
Local Notation hNy := (@mk2_6_11_load_seminorm R E k mu p hm (ltW hp)).
Local Notation Ky := (@gt_7_5_seminorm_kernel R Wy Ny hNy).
Local Notation prY := (@quotient_projection R Wy Ky).
Local Notation ret := (@subspace_retraction R F Sy).

Local Definition mk2_6_11_linear_representative_load : {linear W -> Range} :=
  @linear_comp R W Wy Range prY
    (@linear_comp R W F Wy ret (@linear_comp R W V F (hom_as_linear B) value)).

Definition mk2_6_11_load_on_representatives (v : W) : Range := mk2_6_11_linear_representative_load v.

Lemma mk2_6_11_load_on_representativesE (v : W) :
  mk2_6_11_load_on_representatives v = lc (B (value v)) (@hB (value v) (subspace_valP v)).
Proof.
change (prY (ret (B (value v)))=prY (@subspace_lift R F Sy (B (value v)) (@hB (value v) (subspace_valP v)))).
apply: congr1; apply: subspace_val_injective.
rewrite subspace_liftE.
exact: (@subspace_retraction_on R F Sy _ (@hB (value v) (subspace_valP v))).
Qed.

Lemma mk2_6_11_null_jet_components (v : W) : nKer v ->
  measure_almost_everywhere mu [set x | forall j, value v j x=0].
Proof.
move=> hv.
change (ws v=0) in hv.
have hf j : L (value v j) := dirichlet_coordinate_lp (subspace_valP v) j.
have hN j : 0 <= N (value v j).
  exact: (@function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ (hf j)).
have hNj j : N (value v j)=0.
  apply/eqP; rewrite eq_le (hN j) andbT -hv /mk2_6_11_sobolev_representative_norm (bigD1 j) //= lerDl.
  by apply: sumr_ge0=> i _; exact: hN.
have hEach j : measure_almost_everywhere mu [set x | value v j x=0].
  have h := @finite_total_scalar_lp_norm_exact R E mu hm p%:E _ (hf j).
  rewrite hNj in h.
  exact: (@total_scalar_lp_zero_norm_iff R E mu hm p%:E _ (hf j)).1 (esym h).
have hAll := @measure_almost_everywhere_countable R E [the choiceType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type] mu hm setT
  (fun j => [set x | value v j x=0]) (finite_set_countable (@finite_finset J setT)) (fun j _ => hEach j).
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ hAll)=> x hx j.
exact: hx j Logic.I.
Qed.

Lemma mk2_6_11_representative_load_kills_null v :
  nKer v -> mk2_6_11_linear_representative_load v=0.
Proof.
move=> hv.
have h0 : lc (0 : F) (@mk2_6_11_load_coordinates_zero R E k mu p hm (ltW hp)) = 0.
  rewrite /mk2_6_11_load_class.
  have e : @subspace_lift R F (@mk2_6_11_load_subspace R E k mu p hm (ltW hp)) 0
      (@mk2_6_11_load_coordinates_zero R E k mu p hm (ltW hp))=0.
    by apply: subspace_val_injective; rewrite subspace_liftE linear0.
  by rewrite e linear0.
change (mk2_6_11_load_on_representatives v=0).
rewrite -h0 mk2_6_11_load_on_representativesE.
apply: (@mk2_6_11_load_class_eq R E k mu p hm (ltW hp) _ _ _ _).2.
apply: (@measure_almost_everywhere_mono R E mu hm _ _ _ (mk2_6_11_null_jet_components hv))=> x hx.
have he : forall j, value v j x=(0:V) j x := hx.
have h := @hLocal (value v) 0 x he.
by rewrite linear0 in h.
Qed.

Definition mk2_6_11_dirichlet_load_operator : Hom Domain Range :=
  hom_of_linear (@quotient_lift R W nKer Range mk2_6_11_linear_representative_load
    mk2_6_11_representative_load_kills_null).
Lemma mk2_6_11_dirichlet_load_operatorE v :
  mk2_6_11_dirichlet_load_operator (proj v)=mk2_6_11_load_on_representatives v.
Proof.
rewrite /mk2_6_11_dirichlet_load_operator hom_of_linearE.
exact: (@quotient_liftE R W nKer Range mk2_6_11_linear_representative_load
  mk2_6_11_representative_load_kills_null v).
Qed.
End DirichletLoadOperator.
