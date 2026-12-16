(** MK2, Lemma 6.11, p. 18, (2). Take the Laplace solution
    of Menne (2012), 7.6, and put its value and coordinate weak
    derivatives in the Sobolev space used by the continuation. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormedTopology FiniteCoordinates
  HilbertFormCompactness RealNormUP NormMetric Hom HomCompositionDeterminant
  NormDifferentialUP CurrentMapDifferential EllipticSystemForms EllipticL2
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP MeasurableFunctionUP PartialFunctionBasic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FiniteLpLowerLimitFiniteness EllipticCoordinateEnergy
  FunctionLatticeSeminormUP RealPower ExtendedPositivePower.
From GT2001 Require Import SobolevSpaces SobolevOrderZero SobolevGradientLength.
From Giusti2003 Require Import DirichletEuclideanMeasurability DirichletBallPoissonData.
From Menne2012 Require Import AdjointLaplaceDirichlet.
From MK2 Require Import DirichletSobolevSpace DirichletSobolevJets DirichletLoadSpace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletLaplaceRepresentatives.
Variables (R : realType) (n k : nat) (p : R).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation e := (@coordinate_basis R m).
Local Notation B := [set x : E | `|x|<1].
Local Notation mu := (measure_restrict (@euclidean_lebesgue_measure R m) B).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) B).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation J := [the finType of ('I_k + (('I_m * 'I_k) + ('I_m * 'I_m * 'I_k)))%type].
Local Notation V := (GRing.Lmodule.clone R (J -> X -> R^o) _).
Local Notation F := (GRing.Lmodule.clone R (E -> Y) _).
Local Notation G := (@mk2_6_11_sobolev_gradient R m k).
Local Notation D phi := (@current_map_differential R m k B phi).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem mk2_6_11_unit_ball_laplace_representative :
  2 <= p -> m%:R < p ->
  exists C (hB : forall x, B x -> norm_domain_interior NX B x), 0 <= C /\
  forall f : F, @mk2_6_11_load_coordinates R E k mu p f ->
    exists v : V, @mk2_6_11_sobolev_coordinates R m k B hB p v /\
    (\sum_(j : J) N (v j) <= C*N (fun x => NY (f x))) /\
    forall phi, is_elliptic_system_test B phi -> exists s : R,
      I (fun x => dotH (G v x) (D phi x)) s /\ I (fun x => -dotY (f x) (phi x)) s.
Proof.
move=> hp hpDim.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have [K [H0 [C [hB [hK [hH0 [hC hSolve]]]]]]] := @menne_7_6_unit_ball_laplace_adjoint R n k p hp hpDim.
exists (#|J|%:R*C), hB; split; first by rewrite mulr_ge0 ?ler0n.
move=> f hf.
have hMeas := @giusti_10_61_euclidean_value_measurable R E k mu hm (f : E -> YT)
  (fun j => (hf j).2.1).
have hMF := @elliptic_inner_norm_measurable R E mu Y dotY hY _ hm hMeas.
pose len := fun x : E => NY (f x).
have hLen := @gt_sobolev_gradient_length_lp R E k mu hm p hp1 f hf.
have hN0 : 0 <= N len.
  exact: (@function_seminorm_nonnegative R E _ N (@finite_total_scalar_lp_norm_laws R E mu hm p%:E) _ hLen).
have hP := @nonnegative_total_lp_power_integral R E mu hm p len hLen (fun x => inner_norm_nonnegative hY _).
have hPower : I (fun x => real_power (len x) p) (real_power (N len) p).
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  by rewrite real_total_integrand_graph /extended_positive_power.
have [P [hV [hF hW]]] := @hSolve f _ hMF hPower.
have hp0 : 0 < p := lt_le_trans (ltr0n R 2) hp.
have eP : real_power (real_power (N len) p) p^-1 = N len.
  by rewrite real_power_positive_iterate ?invr_gt0 // mulfV ?gt_eqF // real_power_one_exponent.
pose v : V := fun j => match j with
  | inl a => fun x => poisson_value P x a
  | inr (inl (i,a)) => fun x => poisson_gradient P x (e i) a
  | inr (inr (i,l,a)) => poisson_hessian P i l a
  end.
exists v; split.
- constructor.
  + move=> [a|[[i a]|[[i l] a]]] /=.
    * have [W hW0] := (hV a).1.
      exact: hW0.1.
    * exact: (hF i a).1.
    exact: (hW i l a).1.
  + exact: (poisson_first_derivative P).
  + move=> i l j; exact: (poisson_second_derivative P i l j).2.
  move=> j; exact: (hV j).2.1.
split.
- rewrite -mulrA mulr_natl -sumr_const.
  apply: ler_sum=> j _.
  case: j=> [a|[[i a]|[[i l] a]]] /=; rewrite -eP.
  + exact: (hV a).2.2.
  + exact: (hF i a).2.
  exact: (hW i l a).2.
have eF : G v = poisson_gradient P.
  apply: funext=> x.
  rewrite {1}(elliptic_coordinate_hom_expansion (G v x))
    (elliptic_coordinate_hom_expansion (poisson_gradient P x)).
  by apply: eq_bigr=> [[i j]] _; rewrite mk2_6_11_sobolev_gradient_entry.
rewrite eF.
exact: (poisson_equation P).
Qed.
End DirichletLaplaceRepresentatives.
