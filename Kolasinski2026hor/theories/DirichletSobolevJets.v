(** MK2, Lemma 6.11. Recover the actual value, gradient and
    weak Hessian from the coordinates of the Sobolev unknown. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  FiniteCoordinates FieldCoordinateExpansion NormDifferentialUP HomCompositionDeterminant MeasureRestriction TotalScalarLpUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevSpaces.
From Giusti2003 Require Import DirichletGradientAssembly.
From MK2 Require Import DirichletSobolevSpace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletSobolevJets.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hX)).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation e := (@coordinate_basis R m).
Local Notation Ix0 j := (inl j : J).
Local Notation Ix1 i j := (inr (inl (i,j)) : J).
Local Notation Ix2 i l j := (inr (inr (i,l,j)) : J).

Definition mk2_6_11_sobolev_value (u : V) x : Y := [ffun j => u (Ix0 j) x].
Definition mk2_6_11_sobolev_gradient (u : V) x : H :=
  @giusti_10_61_assemble_gradient R m k (fun i j => u (Ix1 i j) x).
Definition mk2_6_11_sobolev_hessian (u : V) i l j x := u (Ix2 i l j) x.
Local Notation value := mk2_6_11_sobolev_value.
Local Notation G := mk2_6_11_sobolev_gradient.
Local Notation W := mk2_6_11_sobolev_hessian.

Lemma mk2_6_11_sobolev_gradient_entry u x i j : G u x (e i) j = u (Ix1 i j) x.
Proof. exact: giusti_10_61_assembled_gradientE. Qed.
Lemma mk2_6_11_sobolev_gradient_affine c u v x : G (c*:u+v) x=c*:G u x+G v x.
Proof.
apply: hom_ext=> y.
rewrite -(@field_coordinate_expansion R m y).
have eSum (L : Hom X Y) : L (\sum_(i < m) y i*:e i) = \sum_(i < m) y i*:L (e i).
  rewrite (linear_sum (hom_as_linear L)) /=.
  apply: eq_bigr=> i _.
  change (hom_as_linear L (y i*:e i) = y i*:hom_as_linear L (e i)).
  by rewrite linearZ.
rewrite !eSum.
apply: eq_bigr=> i _; congr (_ *: _).
apply/ffunP=> j.
by rewrite hom_addE hom_scaleE !ffunE !mk2_6_11_sobolev_gradient_entry.
Qed.

Variable U : set XT.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Variable p : R.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation Weak i := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).
Local Notation Tr := (@in_zero_trace_sobolev_space R m U hU 1%N p).

Theorem mk2_6_11_sobolev_jet_properties (u : V) :
  @mk2_6_11_sobolev_coordinates R m k U hU p u ->
  (forall j, L (fun x => value u x j) /\ Tr (fun x => value u x j)) /\
  (forall i j, L (fun x => G u x (e i) j) /\ Weak i (fun x => value u x j) (fun x => G u x (e i) j)) /\
  (forall i l j, L (W u i l j) /\ Weak i (fun x => G u x (e l) j) (W u i l j)).
Proof.
move=> [hu hF hW hT].
have e0 j : (fun x => value u x j)=u (Ix0 j) by apply: funext=> x; rewrite /value ffunE.
have e1 i j : (fun x => G u x (e i) j)=u (Ix1 i j).
  by apply: funext=> x; rewrite mk2_6_11_sobolev_gradient_entry.
split.
- by move=> j; rewrite e0; split; [exact: hu | exact: hT].
split.
- by move=> i j; rewrite e0 e1; split; [exact: hu | exact: hF].
by move=> i l j; rewrite e1; split; [exact: hu | exact: hW].
Qed.
End DirichletSobolevJets.
