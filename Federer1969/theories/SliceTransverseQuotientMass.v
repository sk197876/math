(** Federer (1969), 4.3.11, p. 449: the transverse chart growth
    gives a uniform mass bound on the ball quotients of 4.3.1,
    p. 437. Use the variation estimate on p. 436 and the unit
    comass test characterization of mass in 4.1.7, p. 358. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals constructive_ereal topology ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm LipschitzUP LipschitzBasic MetricClosedBalls
  EuclideanLebesgueDimensions EuclideanBallVolume SmoothCompactSet CurrentSpaces CurrentDomain
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentIntegrationCriterion NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP FlatCurrentsUP
  MeasureUP MeasureBasic MapSliceDefinition MapSliceLimitExtension SlicePropertiesMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuotientMass.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables N n k : nat.
Local Notation m := (k+n)%N.
Local Notation X := (R_n R N).
Local Notation Y := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R N)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation UT := (current_domain R N U).
Local Notation Cv d := (@current_space R h2 N U hU d).
Local Notation Dt := (@current_test_space R h2 N U hU k).
Local Notation Ev := (@current_value R h2 N U hU k).
Local Notation M d := (@CurrentMass.value R h2 N d U hU).
Variable f : X -> Y.
Hypothesis hf : @is_locally_metric_lipschitz R XT YT U f.
Variable K : smooth_compact_set hNX U.
Variable T : Cv m.
Hypotheses (hTK : @is_flat_current_supported_in R h2 N m U hU K T)
  (hFinite : (M m T< +oo)%E)
  (hRep : @is_integration_representable_current R h2 N m U hU T).
Let hTF : @is_flat_current R h2 N m U hU T := ex_intro _ K hTK.
Variable L : R.
Hypothesis hL : @is_least_metric_lipschitz_constant R XT YT (smooth_compact_carrier K) f L.
Variable z : Y.
Local Notation mu := (@NormalisedCurrent.measure R h2 N m U hU T hRep).
Local Notation rad r := (euclidean_unit_ball_volume R n*r^+n).
Local Notation Q r := (@map_slice_ball_quotient R h2 N n k U hU f hf T hTF z r).
Local Notation E r := [set x : UT | @metric_closed_ball R [the metricType R of YT] z r (f (set_val x))].

(** Source for [slice_transverse_quotient_mass_bound]: the localized
    mass bound for 4.3.11, p. 449. Here a is the bound on the mass
    of the target preimage divided by the ball volume. *)
Theorem slice_transverse_quotient_mass_bound a r : 0<=a -> 0<r ->
  (mu (E r)<=(a*rad r)%:E)%E -> (M k (Q r)<=(L^+n*a)%:E)%E.
Proof.
move=> ha hr hBound.
have hL0 := (least_metric_lipschitz_bound hL).1.
have hLpow : 0<=L^+n := exprn_ge0 _ hL0.
have hr0 : 0<rad r := mulr_gt0 (@euclidean_unit_ball_volumeE R n).2 (exprn_gt0 _ hr).
have hBase := normalised_distribution_representation_laws (@NormalisedCurrent.laws R h2 N m U hU T hRep).
have hMu := distribution_representation_measure hBase.
have hNum : mu (E r) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hMu _)); exact: le_lt_trans hBound (ltry _).
have hFine : fine (mu (E r))<=a*rad r by rewrite -lee_fin fineK.
have hQ := @slice_quotient_mass_bound R h2 N n k U hU f hf K L hL T hTK hFinite hRep hTF z r hr.
apply: le_trans hQ _.
change (is_true ((((rad r)^-1*(L^+n*fine (mu (E r))))%:E)<=(L^+n*a)%:E)%E).
rewrite lee_fin.
have e : (rad r)^-1*(L^+n*(a*rad r))=(L^+n*a)*((rad r)^-1*rad r) by ring.
have eCancel : (rad r)^-1*(L^+n*(a*rad r))=L^+n*a.
  by rewrite e (mulVf (lt0r_neq0 hr0)) mulr1.
rewrite -eCancel; apply: ler_wpM2l (ler_wpM2l hLpow hFine).
by rewrite invr_ge0; exact: ltW hr0.
Qed.

(** Source for [slice_transverse_mass_at_level]: the weak limit in
    Federer 4.3.1, p. 437, has the same mass bound by the mass
    definition in 4.1.7, p. 358, as used in 4.3.11, p. 449. *)
Corollary slice_transverse_mass_at_level a r0 (S : Cv k) : 0<=a -> 0<r0 ->
  (forall r, 0<r -> r<r0 -> (mu (E r)<=(a*rad r)%:E)%E) ->
  @is_map_slice_at R h2 N n k U hU f hf T hTF z S -> (M k S<=(L^+n*a)%:E)%E.
Proof.
move=> ha hr0 hGrowth hSlice.
pose P r := if r<r0 then Q r else 0.
have hWeak (psi : Dt) : map_slice_radial_limit (fun r=>Ev (P r) psi) (Ev S psi).
  move=> e he; have [d [hd hD]] := hSlice psi e he.
  exists (Num.min r0 d); split; first by rewrite lt_min hr0 hd.
  move=> r hr; rewrite lt_min=> /andP [hrB hrD].
  by rewrite /P hrB; exact: hD hr hrD.
have hP r : 0<r -> (M k (P r)<=(L^+n*a)%:E)%E.
  move=> hr; rewrite /P; case: (boolP (r<r0))=> hR.
  - exact: (@slice_transverse_quotient_mass_bound a r ha hr (hGrowth r hr hR)).
  rewrite current_mass_zero lee_fin.
  exact: (mulr_ge0 (exprn_ge0 _ (least_metric_lipschitz_bound hL).1) ha).
apply: (@slice_mass_radial_bound R h2 N k U hU P S (fun _=>L^+n*a) _ hWeak hP).
move=> e he; exists 1; split; first exact: ltr01.
by move=> r _ _; rewrite subrr normr0.
Qed.
End QuotientMass.
