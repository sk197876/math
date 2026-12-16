(** MK2, Lemma 6.11, p. 18, (2)–(5). Separate the
    Sobolev norm into value, first and second derivative terms. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanLebesgueDimensions InnerMetric
  InnerNorm HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP FiniteCoordinates
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm
  FunctionLatticeSeminormUP.
From GT2001 Require Import SobolevNormQuotient.
From MK2 Require Import DirichletSobolevSpace DirichletGradientLength.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletJetNorms.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass : 0 <= mass).
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U).
Hypothesis hVol : mu setT=mass%:E.
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J0 := [the finType of 'I_k].
Local Notation J1 := [the finType of ('I_m * 'I_k)%type].
Local Notation J2 := [the finType of ('I_m * 'I_m * 'I_k)%type].
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation S := (@mk2_6_11_sobolev_subspace R m k U hU p mass hp hMass hVol).
Local Notation W := (subspace_space S).
Local Notation value := (@subspace_val R V S).
Local Notation ws := (@mk2_6_11_sobolev_representative_norm R m k U hU p mass hp hMass hVol).
Local Notation hws := (@mk2_6_11_sobolev_representative_norm_laws R m k U hU p mass hp hMass hVol).
Local Notation K := (@mk2_6_11_sobolev_space R m k U hU p mass hp hMass hVol).
Local Notation NK := (@mk2_6_11_sobolev_space_norm R m k U hU p mass hp hMass hVol).
Local Notation ker := (@gt_7_5_seminorm_kernel R W ws hws).
Local Notation proj := (@quotient_projection R W ker).
Local Notation Q0 j := (inl j : J).
Local Notation Q1 q := (inr (inl q) : J).
Local Notation Q2 q := (inr (inr q) : J).

Definition mk2_6_11_value_coordinate_norm (z : K) := \sum_(j : J0) N (value (repr z) (Q0 j)).
Definition mk2_6_11_gradient_coordinate_norm (z : K) := \sum_(q : J1) N (value (repr z) (Q1 q)).
Definition mk2_6_11_hessian_coordinate_norm (z : K) := \sum_(q : J2) N (value (repr z) (Q2 q)).

Theorem mk2_6_11_sobolev_coordinate_norm_split z :
  0 <= mk2_6_11_value_coordinate_norm z /\ 0 <= mk2_6_11_gradient_coordinate_norm z /\
  0 <= mk2_6_11_hessian_coordinate_norm z /\
  NK z=mk2_6_11_value_coordinate_norm z+mk2_6_11_gradient_coordinate_norm z+mk2_6_11_hessian_coordinate_norm z.
Proof.
have hN (q : J) : 0 <= N (value (repr z) q).
  apply: (@function_seminorm_nonnegative R E L N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E)).
  exact: (dirichlet_coordinate_lp (subspace_valP (repr z)) q).
split; first by apply: sumr_ge0=> j _; exact: hN.
split; first by apply: sumr_ge0=> j _; exact: hN.
split; first by apply: sumr_ge0=> j _; exact: hN.
have e : NK z=ws (repr z).
  rewrite -{1}(quotient_projection_surjective z).
  exact: (@gt_7_5_quotient_norm_projection R W ws hws (repr z)).
rewrite e /ws /mk2_6_11_sobolev_representative_norm.
rewrite /mk2_6_11_value_coordinate_norm /mk2_6_11_gradient_coordinate_norm /mk2_6_11_hessian_coordinate_norm !big_sumType.
exact: addrA.
Qed.

Theorem mk2_6_11_sobolev_coordinate_majorants (z : K) :
  let g x := (\sum_(q : J1) `|value (repr z) (Q1 q) x|) in
  let w x := (\sum_(q : J2) `|value (repr z) (Q2 q) x|) in
  L g /\ L w /\ N g <= mk2_6_11_gradient_coordinate_norm z /\ N w <= mk2_6_11_hessian_coordinate_norm z.
Proof.
have hLp q := dirichlet_coordinate_lp (subspace_valP (repr z)) q.
have [hg hG] := @mk2_6_11_absolute_coordinate_sum_lp R E J1 mu hm p (ltW hp) _ (fun q => hLp (Q1 q)).
have [hw hW] := @mk2_6_11_absolute_coordinate_sum_lp R E J2 mu hm p (ltW hp) _ (fun q => hLp (Q2 q)).
exact: (conj hg (conj hw (conj hG hW))).
Qed.
End DirichletJetNorms.
