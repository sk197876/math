(** Kolasiński, Lemma 10.5. Use the same larger comparison solution
    at both radii. Its restriction is homogeneous, and the same
    barycentre differential can be used in both trace conditions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts InnerMetric InnerNorm
  EuclideanLebesgueDimensions MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm CurrentMapDifferential.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace DecayCommonComparisonFamily
  DecayMeanComparisonEnergy DecayComparisonBoundaryData DecayComparisonRestriction DecayComparisonSobolevRestriction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetBoundaryEnergy.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation mu r := (measure_restrict (@euclidean_lebesgue_measure R m) (U r)).
Local Notation L2 r f := (total_scalar_lp (mu r) (2:R)%:E f).
Local Notation norm2 r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E f).
Local Notation error A B := (fun x : T => NH (A x-B x)).
Local Notation Trace r := (@mk2_6_16_vector_w1p_zero_trace R m l (U r) (hU r) 2).
Variables (Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o).
Variables (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H).
Local Notation solution r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).

Theorem mk2_10_5_comparison_boundary_energy (r b a : R) :
  r <= b -> b <= a -> solution r -> solution a -> L2 b (error (F a) (D a (v a))) ->
  Trace r (fun x => v r x-g x) (fun x => D r (v r) x-F a x) /\
  norm2 r (error (F a) (D r (v r))) <= 3*norm2 b (error (F a) (D a (v a))).
Proof.
move=> rb ba local large error_large.
have [smooth_r [sob_g [sob_u [trace [action [compare [gradient _]]]]]]] := local.
have [smooth_a [sob_large [sob_w [_ [action_a [_ [gradient_a _]]]]]]] := large.
have ra := le_trans rb ba.
have [trace_large compare_large] := @mk2_9_23_reuse_barycentre_gradient R m l r a (v r) g
  (D r (v r)) (F r) (F a) dG ra gradient gradient_a sob_large sob_g sob_u trace compare.
have [sob_w_r [action_r _]] := @mk2_9_23_restrict_smooth_comparison R m l (v a) dG a r ra smooth_a sob_w action_a.
have sob_g_r := @mk2_9_23_comparison_sobolev_restriction R m l r a ra 2 g (F a) (ler1n R 2) sob_large.
split; first exact trace_large.
exact: (@mk2_9_23_mean_comparison_energy R m l r b (v r) g (v a)
  (D r (v r)) (F a) (D a (v a)) dG rb sob_u sob_g_r sob_w_r action_r error_large compare_large).1.
Qed.

End DecayJetBoundaryEnergy.
