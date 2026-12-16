(** MK2, Lemma 6.11, p. 18. The zero-trace second-order
    Sobolev domain in the continuity argument. Store the weak
    derivatives in coordinates and quotient the Sobolev seminorm
    by its null space. *)
From mathcomp Require Import all_boot all_order all_algebra finmap generic_quotient
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions NormDifferentialUP
  MetricSequentialCompleteness CompleteMetricUP RealErrorOrderLimit ExtendedRealOrderLimit
  ModuleQuotient SubspaceCarrier MeasureUP MeasureRestriction TotalScalarLpUP
  TotalScalarLpClosure TotalScalarLpLattice TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  SymmetricMultiIndices.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevLocalIntegrability SobolevLpComplete
  SobolevLpWeakClosure SobolevTraceGradientApproximation SobolevFirstOrderCoordinateTrace.
From GT2001 Require Import SobolevZeroTraceLimit SobolevLinearFamilies SobolevTraceLinear SobolevNormQuotient.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.
Local Open Scope quotient_scope.

Section DirichletSobolevSpace.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E)).
Local Notation mu := (measure_restrict Leb (U : set E)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set E)).
Variables p mass : R.
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation Ix0 j := (inl j : J).
Local Notation Ix1 i j := (inr (inl (i,j)) : J).
Local Notation Ix2 i l j := (inr (inr (i,l,j)) : J).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Tr := (@in_zero_trace_sobolev_space R m U hU 1%N p).

Record mk2_6_11_sobolev_coordinates (v : V) : Prop := {
  dirichlet_coordinate_lp : forall q, L (v q);
  dirichlet_coordinate_first : forall i j, Weak i (v (Ix0 j)) (v (Ix1 i j));
  dirichlet_coordinate_second : forall i l j, Weak i (v (Ix1 l j)) (v (Ix2 i l j));
  dirichlet_coordinate_trace : forall j, Tr (v (Ix0 j))
}.

Lemma mk2_6_11_sobolev_coordinates_zero : mk2_6_11_sobolev_coordinates 0.
Proof.
have hP : (1 <= p%:E)%E by rewrite lee_fin ltW.
constructor.
- move=> q; exact: (@total_scalar_lp_zero R E mu hm p%:E hP).
- move=> i j; exact: (@gt_7_5_weak_derivative_zero R m U hU p mass hp hMass0 hMass).
- move=> i l j; exact: (@gt_7_5_weak_derivative_zero R m U hU p mass hp hMass0 hMass).
move=> j; exact: (@gt_7_5_zero_trace_zero R m 1%N U hU p mass hp hMass0 hMass).
Qed.

Lemma mk2_6_11_sobolev_coordinates_affine c v w :
  mk2_6_11_sobolev_coordinates v -> mk2_6_11_sobolev_coordinates w ->
  mk2_6_11_sobolev_coordinates (c*:v+w).
Proof.
move=> [hv hV1 hV2 htV] [hw hW1 hW2 htW].
have hD i (q r : J) : Weak i (v q) (v r) -> Weak i (w q) (w r) ->
    Weak i ((c*:v+w) q) ((c*:v+w) r).
  move=> h0 h1.
  apply: (@weak_derivative_add R m U hU 1%N (gt_one_coordinate_multiindex i) _ _ _ _ _ h1).
  exact: (@gt_7_5_weak_derivative_scale R m U hU p mass hp hMass0 hMass 1%N
    (gt_one_coordinate_multiindex i) c _ _ (hv q) (hv r) h0).
constructor.
- move=> q; exact: (@total_scalar_lp_add R E mu hm p%:E _ _
    (@total_scalar_lp_scale R E mu hm p%:E c _ (hv q)) (hw q)).
- move=> i j; exact: (@hD i (Ix0 j) (Ix1 i j) (hV1 i j) (hW1 i j)).
- move=> i l j; exact: (@hD i (Ix1 l j) (Ix2 i l j) (hV2 i l j) (hW2 i l j)).
move=> j; exact: (@gt_7_5_zero_trace_affine R m 1%N U hU p mass hp hMass0 hMass c _ _ (htV j) (htW j)).
Qed.

Definition mk2_6_11_sobolev_subspace : @subspace R V :=
  @Subspace R V mk2_6_11_sobolev_coordinates mk2_6_11_sobolev_coordinates_zero
    (fun v w hv hw => let h := @mk2_6_11_sobolev_coordinates_affine 1 v w hv hw in
      eq_ind _ mk2_6_11_sobolev_coordinates h _ (congr1 (fun z => z+w) (scale1r v)))
    (fun c v hv => let h := @mk2_6_11_sobolev_coordinates_affine c v 0 hv mk2_6_11_sobolev_coordinates_zero in
      eq_ind _ mk2_6_11_sobolev_coordinates h _ (addr0 (c*:v))).

Local Notation W := (subspace_space mk2_6_11_sobolev_subspace).
Local Notation val := (@subspace_val R V mk2_6_11_sobolev_subspace).
Local Notation component v j := (N (val v j)).

Definition mk2_6_11_sobolev_representative_norm (v : W) : R := \sum_(j : J) component v j.

Lemma mk2_6_11_sobolev_representative_norm_laws :
  is_real_seminorm mk2_6_11_sobolev_representative_norm.
Proof.
have hN := @finite_total_scalar_lp_norm_laws R E mu hm p%:E.
have hL (v : W) j : L (val v j) := dirichlet_coordinate_lp (subspace_valP v) j.
constructor.
- move=> v; apply: sumr_ge0=> j _.
  exact: (@function_seminorm_nonnegative R E L N hN _ (hL v j)).
- move=> c v; rewrite /mk2_6_11_sobolev_representative_norm mulr_sumr.
  apply: eq_bigr=> j _.
  rewrite linearZ /=.
  exact: (@function_seminorm_scale R E L N hN c _ (hL v j)).
move=> v w; rewrite /mk2_6_11_sobolev_representative_norm -big_split.
apply: ler_sum=> j _; rewrite linearD /=.
exact: (@function_seminorm_triangle R E L N hN _ _ (hL v j) (hL w j)).
Qed.

Local Notation ws := mk2_6_11_sobolev_representative_norm.
Local Notation hws := mk2_6_11_sobolev_representative_norm_laws.
Local Notation kernel := (@gt_7_5_seminorm_kernel R W ws hws).
Definition mk2_6_11_sobolev_space : lmodType R := [the lmodType R of module_quotient kernel].
Definition mk2_6_11_sobolev_space_norm : mk2_6_11_sobolev_space -> R := @gt_7_5_quotient_norm R W ws hws.
Lemma mk2_6_11_sobolev_space_norm_laws : is_real_norm mk2_6_11_sobolev_space_norm.
Proof. exact: gt_7_5_quotient_norm_is_norm. Qed.
End DirichletSobolevSpace.
