(** Menne (2010), Lemma 3.9, pp. 383–384. Prove the estimate
    on the annulus by normalising counterexamples and invoking
    the gap in Lemma 3.7, then iterate on concentric restrictions. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology sequences normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  CoveringFamilyUP MetricClosedBalls MetricSubsetBackground EuclideanBallVolume RealPower
  CompactSupportFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds AllardLocalFirstVariation
  AllardCompactnessStatement AllardCompactnessTheorem AllardWeakTopology.
From Menne2010 Require Import QuasiMonotonicityCentred QuasiMonotonicityContradiction
  QuasiMonotonicityNormalisation QuasiMonotonicitySmallTilt.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section QuasiMonotonicity.
Variables (R : realType) (k l : nat).
Local Notation m := (k.+1+l)%N.
Local Notation X := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation G := (projection_grassmann R m k.+1).
Local Notation GB := (grassmann_bundle R m k.+1).
Local Notation pi := (@grassmann_bundle_point R m k.+1).
Local Notation B1 := (@metric_open_ball R X (0:X) 1).
Local Notation L W := (@metric_subset R GB (pi @^-1` W)).
Local Notation KC W := (@compactly_supported_continuous_functions R (L W)).
Local Notation weight W V := (@local_varifold_weight R m k.+1 W V).
Local Notation variation W V := (@allard_local_total_first_variation R m k.+1 W V).
Local Notation omega := (euclidean_unit_ball_volume R k.+1).
Local Notation exponent := (1-k.+1%:R^-1).
Local Notation mass_bound M a r V rho :=
  ((weight (metric_open_ball a r) V (metric_closed_ball a rho) <= (M*omega*rho^+k.+1)%:E)%E).

Theorem menne_3_9 (M lambda : R) : 0 < M -> (forall j : nat, M <> j%:R) -> 0 < lambda < 1 ->
  exists epsilon : R, 0 < epsilon /\
    forall (a : X) (r : R) (V : set (L (metric_open_ball a r)) -> \bar R),
      0 < r -> @menne_3_9_data R k l a r M epsilon V ->
      forall rho, 0 < rho <= lambda*r -> mass_bound M a r V rho.
Proof.
move=> M0 nonintegral lambda_range.
have [l0 l1] := andP lambda_range.
have square0 : 0 < lambda^+2 by rewrite exprn_gt0.
have ordered : lambda^+2 < lambda by rewrite expr2 -[lambda in ltRHS]mulr1 ltr_pM2l.
have compactness := @allard_6_4 R m k (leq_addr l k.+1).
have [D [D0 diameter]] := @menne_3_9_grassmann_diameter R k l.
have annulus : exists epsilon : R, 0 < epsilon /\
    forall (a : X) r (V : set (L (metric_open_ball a r)) -> \bar R),
      0 < r -> @menne_3_9_data R k l a r M epsilon V ->
      forall rho, lambda^+2*r <= rho <= lambda*r -> mass_bound M a r V rho.
  apply: contrapT=> failure.
  pose e j : R := (j.+1%:R)^-1.
  have e0 j : 0 < e j by rewrite /e invr_gt0 ltr0n.
  have e1 j : e j <= 1 by rewrite /e invf_le1 ?ltr0n ?ler1n.
  have e_zero : (fun j => (e j : R^o)) @ \oo --> 0 := @cvg_harmonic R.
  pose C := real_power (M*omega) exponent.
  have C0 : 0 <= C := real_power_nonnegative _ _.
  pose TData := (G * R * allard_weak_space R (L B1))%type.
  have counter j : exists data : TData,
      let T := data.1.1 in let rho := data.1.2 in let V := data.2 in
      is_local_integral_varifold V /\ (weight B1 V B1 <= (M*omega)%:E)%E /\
      (variation B1 V B1 <= (e j*C)%:E)%E /\
      (forall F, KC B1 F -> (forall z, 0 <= F z <= 1) ->
        radon_value V (fun z => F z * mdist T (set_val z).2) <= e j*(M*omega+D)) /\
      lambda^+2 <= rho <= lambda /\
      ((M*omega*rho^+k.+1)%:E < weight B1 V (metric_closed_ball (0%R:X) rho))%E.
    apply: contrapT=> no_counter; apply: failure; exists (e j); split; first exact: e0.
    move=> a r V r0 input rho bounds.
    rewrite leNgt; apply/negP=> bad; apply: no_counter.
    have [T [W [integral [mass [variation_bound [tilt large]]]]]] :=
      @menne_3_9_counterexample_normalisation R k l M (e j) D a r rho V
        (ltW M0) (e0 j) r0 D0 diameter input bad.
    have normalised_bounds : lambda^+2 <= rho/r <= lambda.
      by rewrite ler_pdivlMr // ler_pdivrMr.
    by exists ((T,rho/r),W); split=> //; split=> //; split=> //; split=> //; split.
  have [d counterexample] := choice counter.
  have var_zero : (fun j => (e j*C : R^o)) @ \oo --> 0.
    by rewrite -[0](@mul0r R C); exact: cvgM e_zero (cvg_cst C).
  have tilt_zero : (fun j => (e j*(M*omega+D) : R^o)) @ \oo --> 0.
    by rewrite -[0](@mul0r R (M*omega+D)); exact: cvgM e_zero (cvg_cst (M*omega+D)).
  have var_bound j : e j*C <= C /\ (variation B1 (d j).2 B1 <= (e j*C)%:E)%E.
    split; first exact: ler_piMl C0 (e1 j).
    exact: (counterexample j).2.2.1.
  exact: (@menne_3_9_no_normalised_countersequence R k l M (lambda^+2) lambda
    (fun j => (d j).2) (fun j => (d j).1.1) (fun j => (d j).1.2)
    (fun j => e j*C) (fun j => e j*(M*omega+D)) C compactness M0 nonintegral square0 ordered l1 C0
    (fun j => (counterexample j).1) (fun j => (counterexample j).2.1) var_bound
    (fun j => (counterexample j).2.2.2.1) var_zero tilt_zero
    (fun j => (counterexample j).2.2.2.2.1) (fun j => (counterexample j).2.2.2.2.2)).
have [epsilon [eps0 bound]] := annulus.
exists epsilon; split; first exact: eps0.
exact: (@menne_3_9_from_annular_estimate R k l M lambda epsilon lambda_range bound).
Qed.

End QuasiMonotonicity.
