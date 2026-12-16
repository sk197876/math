(** Kolasiński, Lemma 10.5. Apply the Dirichlet energy estimate to
    v_s and v_t with the same larger solution v_(128s). Poincaré
    on the original Dirichlet balls gives the corresponding value bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts InnerMetric InnerNorm
  EuclideanLebesgueDimensions MeasureRestriction TotalScalarLpUP TotalScalarLpFiniteSeminorm CurrentMapDifferential
  MetricClosedBalls CoveringFamilyUP NormDifferentialUP.
From GT2001 Require Import PotentialMorreyMollification.
From MK2 Require Import VectorSobolevTrace EnergyTestGradient
  DecayCommonComparisonFamily DecayComparisonSobolevRestriction DecayJetBoundaryEnergy DecayJetPairEnergy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayJetPairFromComparison.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation H := (Hom X Y).
Local Notation IP := (@euclidean_inner_productP R m).
Local Notation JP := (@euclidean_inner_productP R l).
Local Notation T := (inner_metric_space IP).
Local Notation NX := (inner_norm IP).
Local Notation NY := (inner_norm JP).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R m l)).
Local Notation U r := ([set x : T | NX (x-0) < r]).
Local Notation B r := (@metric_open_ball R T (0%R:T) r).
Local Notation hU r := (@gt_ball_norm_domain_interior R m 0 r).
Local Notation D r f := (@current_map_differential R m l (U r) f).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation mu r := (measure_restrict Leb (U r)).
Local Notation L2 r f := (total_scalar_lp (mu r) (2:R)%:E f).
Local Notation norm2 r f := (finite_total_scalar_lp_norm (mu r) (2:R)%:E f).
Local Notation error A B := (fun x : T => NH (A x-B x)).
Local Notation values A B := (fun x : T => NY (A x-B x)).
Local Notation Trace S hS := (@mk2_6_16_vector_w1p_zero_trace R m l S hS 2).
Variables (Gamma0 : R) (Gamma : nat -> R) (dPhi dG : H -> Hom H R^o).
Variables (g : X -> Y) (v : R -> X -> Y) (F : R -> X -> H).
Local Notation solution r :=
  (@mk2_9_23_comparison_solution_data R k l Gamma0 Gamma dPhi dG r (U r) (hU r) g (v r) (F r)).

Local Lemma metric_ball r : B r = U r.
Proof. by apply/seteqP; split=> x; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE. Qed.

Local Lemma trace_on_metric_ball r (hB : forall x, B r x -> norm_domain_interior NX (B r) x) u G :
  Trace (U r) (hU r) u G -> Trace (B r) hB u G.
Proof.
have transport (S : set T) (hS : forall x, S x -> norm_domain_interior NX S x) :
    S = U r -> Trace (U r) (hU r) u G -> Trace S hS u G.
  move=> same; subst S.
  by have -> : hS = hU r by apply: Prop_irrelevance.
exact: transport _ hB (metric_ball r).
Qed.

Theorem mk2_10_5_pair_energy_of_comparison_family (s t : R) :
  0 < s -> s <= t <= 2*s -> (forall r, 0 < r -> solution r) ->
  let a := 4096*s in let b := 64*s in let r := 32*s in let r' := 32*t in
  let E := norm2 b (error (F a) (D a (v a))) in
  L2 b (error (F a) (D a (v a))) /\
  L2 r (error (D r (v r)) (D r' (v r'))) /\
  norm2 r (error (D r (v r)) (D r' (v r'))) <= 6*E /\
  L2 r (values (v r) (v r')) /\
  norm2 r (values (v r) (v r')) <= (32+64)*2*3*s*E.
Proof.
move=> s0 /[dup] order /andP[st t2s] comparisons a b r r' E.
have m0 : (0 < m)%N := ltn0Sn k.
have t0 := lt_le_trans s0 st.
have r0 : 0 < r by rewrite /r mulr_gt0 ?ltr0n.
have r'0 : 0 < r' by rewrite /r' mulr_gt0 ?ltr0n.
have a0 : 0 < a by rewrite /a mulr_gt0 ?ltr0n.
have rb : r <= b by rewrite /r /b ler_pM2r ?ler_nat.
have r'b : r' <= b.
  have size : (32:R)*(2*s) = 64*s by ring.
  rewrite /r' /b -size.
  exact: (@ler_wpM2l R 32 (ler0n R 32) _ _ t2s).
have ba : b <= a by rewrite /b /a ler_pM2r ?ler_nat.
have data_a := comparisons a a0.
have [smooth_a [sob_g [sob_u _]]] := data_a.
have sub_g := @mk2_9_23_comparison_sobolev_restriction R m l b a ba 2 g (F a) (ler1n R 2) sob_g.
have sub_u := @mk2_9_23_comparison_sobolev_restriction R m l b a ba 2 (v a) (D a (v a)) (ler1n R 2) sob_u.
have error_large : L2 b (error (F a) (D a (v a))).
  exact: (@mk2_6_16_hom_difference_l2 R m l (U b) _ _ sub_g.2.1 sub_u.2.1 sub_g.2.2.2.1 sub_u.2.2.2.1).
have [trace_s energy_s] := @mk2_10_5_comparison_boundary_energy R k l Gamma0 Gamma dPhi dG g v F r b a
  rb ba (comparisons r r0) data_a error_large.
have [trace_t energy_t] := @mk2_10_5_comparison_boundary_energy R k l Gamma0 Gamma dPhi dG g v F r' b a
  r'b ba (comparisons r' r'0) data_a error_large.
have ball_interior u x : B u x -> norm_domain_interior NX (B u) x.
  rewrite metric_ball.
  exact: (@gt_ball_norm_domain_interior R m 0 u x).
have error_sym (A B' : X -> H) : error A B' = error B' A.
  apply: funext=> x.
  by rewrite -[NH (A x-B' x)]inner_normN opprB.
have energy_on_ball u (given : norm2 u (error (F a) (D u (v u))) <= 3*E) :
    finite_total_scalar_lp_norm (measure_restrict Leb (B u)) (2:R)%:E
      (error (D u (v u)) (F a)) <= 3*E.
  rewrite metric_ball error_sym.
  exact given.
have bound := @mk2_10_5_pair_energy_and_poincare R m l s t (v r) (v r') g (D r (v r)) (F a) (D r' (v r'))
  (ball_interior r) (ball_interior r') E m0 s0 order
  (trace_on_metric_ball (ball_interior r) trace_s) (trace_on_metric_ball (ball_interior r') trace_t)
  (energy_on_ball r energy_s) (energy_on_ball r' energy_t).
split; first exact error_large.
by move: bound; rewrite (metric_ball r).
Qed.

End DecayJetPairFromComparison.
