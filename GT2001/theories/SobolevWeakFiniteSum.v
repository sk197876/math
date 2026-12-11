(** Gilbarg and Trudinger (2001), §7.3, (7.16), p. 149.
    Add the signed weak derivative identity over a finite family
    of integrable components. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormClassOneLinear
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction TotalScalarLpUP TotalScalarLpClosure.
From GT2001 Require Import WeakDerivative SobolevClassicalDerivative SobolevLocalIntegrability
  SobolevTraceGradientApproximation.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeakFiniteSum.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hMu := (measure_restrict_is_measure hm (U : set T)).
Variables (p mass : R).
Hypotheses (hp : 1 < p) (hMass0 : 0 <= mass) (hMass : mu setT=mass%:E).
Local Notation L := (total_scalar_lp mu p%:E).
Variable i : 'I_m.
Local Notation Weak := (has_weak_derivative hU (gt_one_coordinate_multiindex i)).

Local Lemma gt_7_3_weak_zero : Weak (fun _ => 0) (fun _ => 0).
Proof.
have hpE : (1 <= p%:E)%E by rewrite lee_fin ltW.
have hLp := @total_scalar_lp_zero R T mu hMu p%:E hpE.
have hLocal := @gt_7_22_lp_locally_integrable R m U p mass _ hp hMass0 hMass hLp.
have h := @gt_7_22_classical_first_weak_derivative R m U hU (fun _ => 0)
  (fun _ => 0) i (@norm_class_one_constant_field R X R^o NX (fun t => `|t|) (inner_norm_real_norm hX) (scalar_absolute_value_norm R) U 0 hU) hLocal.
have e : (fun _ : X => (0 : Hom X R^o) (@coordinate_basis R m i)) = fun _ => 0.
  by apply: funext=> x; rewrite hom_zeroE.
by rewrite e in h; exact: h hLocal.
Qed.

Theorem gt_7_3_finite_weak_sum (I : finType) (f g : I -> X -> R) :
  (forall j, L (f j) /\ L (g j) /\ Weak (f j) (g j)) ->
  L (fun x => \sum_j f j x) /\ L (fun x => \sum_j g j x) /\
  Weak (fun x => \sum_j f j x) (fun x => \sum_j g j x).
Proof.
move=> h.
have hpE : (1 <= p%:E)%E by rewrite lee_fin ltW.
have h0 := @total_scalar_lp_zero R T mu hMu p%:E hpE.
have hSeq (r : seq I) :
  L (fun x => \sum_(j <- r) f j x) /\ L (fun x => \sum_(j <- r) g j x) /\
  Weak (fun x => \sum_(j <- r) f j x) (fun x => \sum_(j <- r) g j x).
  elim: r=> [|j r [hF [hG hD]]].
  - have e (u : I -> X -> R) : (fun x => \sum_(j <- [::]) u j x) = fun _ => 0.
      by apply: funext=> x; rewrite big_nil.
    rewrite !e; exact: (conj h0 (conj h0 gt_7_3_weak_zero)).
  have e (u : I -> X -> R) : (fun x => \sum_(a <- j::r) u a x) =
    fun x => u j x+\sum_(a <- r) u a x.
    by apply: funext=> x; rewrite big_cons.
  rewrite !e.
  have [hj [hj' hj'']] := h j.
  split; first exact: (@total_scalar_lp_add R T mu hMu p%:E _ _ hj hF).
  split; first exact: (@total_scalar_lp_add R T mu hMu p%:E _ _ hj' hG).
  exact: (@weak_derivative_add R m U hU 1%N (gt_one_coordinate_multiindex i) _ _ _ _ hj'' hD).
exact: (hSeq (index_enum I)).
Qed.
End WeakFiniteSum.
