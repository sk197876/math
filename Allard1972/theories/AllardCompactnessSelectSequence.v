(** Allard (1972), proof of 6.3, pp. 457–458. Select
    good centres for every varifold in the sequence. The
    estimate from 2.7(1) and the mass outside the thin
    region give a vanishing loss on the small ball. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology normedtype sequences lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  Hom MetricSubsetBackground MetricClosedBalls CoveringFamilyUP MeasureUP MeasureBasic
  MeasureSplit MeasureFiniteClosure MeasureScaleIntegral TopologicalBorel MetricDensities PartialFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardCompactnessStatement AllardLocalIntegralDensity AllardLocalFirstVariation
  AllardSuperlevelVariationOpen AllardLocalWeightRegularity AllardSplittingLocal
  AllardOrthogonalComplement AllardExtendedLimits AllardCompactnessGoodCentres
  AllardCompactnessPlaneTilt AllardCompactnessWeakData.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CompactnessSelectSequence.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable T : projection_grassmann R n k.
Local Notation P := (set_val T : Hom E E).
Local Notation Tp := (orthogonal_projector_perp P).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Variable V_ : nat -> set L -> \bar R.
Variables (lambda gamma r : R).
Local Notation mu i := (@local_varifold_weight R n k U (V_ i)).
Local Notation variation i := (@allard_local_total_first_variation R n k U (V_ i)).
Local Notation eta i := (measure_scale r (variation i)).
Local Notation tilt i := (allard_6_3_local_tilt_measure T (V_ i)).
Local Notation s := ((lambda-1)*r).
Local Notation ball := (@metric_closed_ball R X).
Local Notation K := (ball (0:X) s).
Local Notation D := (ball (0:X) (lambda*r)).
Local Notation S := (interior K `&` [set x : X | 2*N (Tp x) < gamma*r]).

Theorem allard_6_3_select_good_sequence :
  1 < lambda -> 0 < gamma -> 0 < r -> open U ->
  (forall i, is_local_integral_varifold (V_ i)) -> (forall i, (mu i U < +oo)%E) ->
  limn_esup (fun i => mu i (K `\` S)) = 0%E ->
  limn_esup (fun i => variation i U) = 0%E -> D `<=` U ->
  limn_esup (fun i => tilt i D) = 0%E ->
  exists (A : nat -> set X) (theta : nat -> X -> nat),
    [ /\ (forall i, borel_set (A i) /\ A i `<=` S),
      (forall i x, A i x -> (0 < theta i x)%N /\
        partial_function_graph (metric_density k (mu i)) x ((theta i x)%:R)%:E),
      (forall i x t, A i x -> 0 < t -> t < r ->
        (r%:E * variation i (ball x t) <= gamma%:E * mu i (ball x t))%E),
      (forall i x t, A i x -> 0 < t -> t < r ->
        (allard_tilt_integral (V_ i) T (ball x t) <= gamma%:E * mu i (ball x t))%E) &
      limn_esup (fun i => mu i (K `\` A i)) = 0%E ].
Proof.
move=> lambda1 gamma0 r0 open_U integral_V_ finite_mass outside_small variation_small D_U tilt_small.
have is_V i := (integral_V_ i).1.
have measure_mu i := allard_local_weight_is_measure (is_V i).
have measure_var i := allard_local_total_first_variation_is_measure (is_V i).
have measure_eta i := measure_scale_is_measure (measure_var i) r0.
have measure_tilt i := (allard_6_3_local_tilt_measure_laws T (is_V i)).1.
have closed_eta i B : closed B -> measure_measurable (eta i) B.
  move=> closed_B; apply: (@measure_scale_measurable R X (variation i) (measure_var i) r B).
  have h := slice_local_variation_measurable (is_V i) (closed_openC closed_B).
  by have := measure_measurable_complement h; rewrite setCK.
have closed_tilt i B : closed B -> measure_measurable (tilt i) B.
  exact: (allard_6_3_local_tilt_measure_laws T (is_V i)).2.
have borel_S : borel_set S by apply: open_borel_set; exact: allard_6_3_thin_region_open.
have contains x t : S x -> 0 < t -> t < r -> ball x t `<=` D.
  move=> [in_K _] t0 tr z xz.
  have dx : mdist (0 : X) x <= s := @interior_subset X K x in_K.
  have h := le_trans (metric_triangle (0 : X) x z) (lerD dx xz).
  apply: le_trans h _; rewrite mulrBl mul1r; lra.
have [B [B0 selection]] := @allard_6_3_good_centres R n k.
pose b : R := B%:R/gamma.
have b0 : 0 <= b by rewrite /b divr_ge0 ?ler0n ?ltW.
have choose i : exists pair : set X * (X -> nat),
    let A := pair.1 in let theta := pair.2 in
    [ /\ borel_set A, A `<=` S,
      (forall x, A x -> (0 < theta x)%N /\
        partial_function_graph (metric_density k (mu i)) x ((theta x)%:R)%:E),
      (forall x t, A x -> 0 < t -> t < r ->
        (eta i (ball x t) <= gamma%:E * mu i (ball x t))%E /\
        (tilt i (ball x t) <= gamma%:E * mu i (ball x t))%E) &
      (mu i (S `\` A) <= b%:E * eta i D + b%:E * tilt i D)%E ].
  have [A [theta good]] := selection (mu i) (eta i) (tilt i) S D r gamma
    (allard_local_weight_derivation_measure open_U (is_V i) (finite_mass i)) (measure_eta i) (measure_tilt i)
    (fun x t => closed_eta i _ (@metric_closed_ball_closed R X x t))
    (fun x t => closed_tilt i _ (@metric_closed_ball_closed R X x t)) borel_S r0 gamma0 contains
    (allard_local_3_5_1_c open_U (integral_V_ i)).
  by exists (A, theta).
have [pair law] := choice choose.
pose A i := (pair i).1.
pose theta i := (pair i).2.
exists A, theta; split.
- by move=> i; have [borel_A sub_A _ _ _] := law i.
- by move=> i; have [_ _ density _ _] := law i.
- by move=> i x t Ax t0 tr; have [_ _ _ bounds _] := law i; exact: (bounds x t Ax t0 tr).1.
- move=> i x t Ax t0 tr; rewrite -allard_6_3_local_tilt_measureE.
  by have [_ _ _ bounds _] := law i; exact: (bounds x t Ax t0 tr).2.
have lost i : (mu i (K `\` A i) <= mu i (K `\` S) + (b%:E * eta i D + b%:E * tilt i D))%E.
  have cover : K `\` A i `<=` (K `\` S) `|` (S `\` A i).
    by move=> x [Kx not_A]; case: (pselect (S x))=> Sx; [right|left].
  have [_ _ _ _ bound] := law i.
  exact: le_trans (measure_binary_cover (measure_mu i) cover) (leeD (lexx _) bound).
apply/le_anti/andP; split; last first.
- rewrite limn_esupE; apply: le_ereal_inf_tmp=> _ [N0 _ <-].
  apply: le_trans (measure_nonnegative (measure_mu N0) (K `\` A N0)) _.
  apply: ereal_sup_ubound; exists N0; first exact: leqnn.
  by [].
apply: limn_esup_le=> e e0.
have pos_e : 0 < e by move: e0; rewrite lte_fin.
pose t := e/(3*(b*(r+1)+1)).
have br0 : 0 <= b*(r+1) by apply: mulr_ge0=> //; lra.
have den0 : 0 < 3*(b*(r+1)+1) by lra.
have t0 : 0 < t by rewrite /t divr_gt0.
have tE : t*(3*(b*(r+1)+1)) = e by rewrite /t divfK ?gt_eqF.
have t0E : (0 < t%:E)%E by rewrite lte_fin.
have h_out := limn_esup_lt (ltac:(by rewrite outside_small) : (limn_esup (fun i => mu i (K `\` S)) < t%:E)%E).
have h_var := limn_esup_lt (ltac:(by rewrite variation_small) : (limn_esup (fun i => variation i U) < t%:E)%E).
have h_tilt := limn_esup_lt (ltac:(by rewrite tilt_small) : (limn_esup (fun i => tilt i D) < t%:E)%E).
have h_two : \forall i \near \oo, (mu i (K `\` S) < t%:E)%E /\ (variation i U < t%:E)%E.
  by apply: (filterS2 _ _ h_out h_var)=> i hi hj; split.
apply: (filterS2 _ _ h_two h_tilt)=> i [hi hj] hk.
have vD := le_trans (measure_mono (measure_var i) D_U) (ltW hj).
have er0 : (0 <= r%:E)%E by rewrite lee_fin ltW.
have eb0 : (0 <= b%:E)%E by rewrite lee_fin.
have eta_bound : (eta i D <= (r*t)%:E)%E.
  change (r%:E * variation i D <= (r*t)%:E)%E.
  rewrite EFinM.
  exact: (@lee_wpmul2l R (r%:E) er0 _ _ vD).
apply: le_trans (lost i) _.
have eta_scaled := @lee_wpmul2l R (b%:E) eb0 _ _ eta_bound.
have tilt_scaled := @lee_wpmul2l R (b%:E) eb0 _ _ (ltW hk).
apply: le_trans (leeD (ltW hi) (leeD eta_scaled tilt_scaled)) _.
rewrite -!EFinM -!EFinD lee_fin -tE.
nra.
Qed.

End CompactnessSelectSequence.
