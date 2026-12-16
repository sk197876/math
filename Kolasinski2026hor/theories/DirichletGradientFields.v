(** MK2, Lemma 7.6. Represent the gradient quotient by actual
    Hom-valued fields so that the Dirichlet energy can be integrated. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates EuclideanHomInnerCharts EuclideanRankOneInner HomCompositionDeterminant
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample RealMetricBackground
  FiniteNormEquivalence FiniteNormMetricPolish NormMetricScaleContinuity RegularityQ2Data
  EllipticCoordinateEnergy FrozenCoefficientRemainder ClassOneWeakHarmonic
  MeasureUP MeasureBasic MeasurableFunctionUP MeasurableTotalBasic BorelFunctionBasic
  MeasurableNormedFunctionUP MeasurableNormedBasic MeasurableTotalNormedArithmetic SeparableTargetNormedMeasurability
  PartialFunctionUP PartialFunctionBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  SummableRealFunctionUP ModuleQuotient SubspaceCarrier TotalScalarLpUP
  MeasureAlmostUP MeasureAlmostBasic TotalScalarLpFiniteSeminorm
  TotalScalarLpZeroCriterion.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct DirichletGradientAssembly.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GradientFields.
Variables (R : realType) (m k : nat).
Local Notation V := (R_n R m).
Local Notation H := (Hom V (R_n R k)).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (real_norm_metric_space GH).
Local Notation ST := (real_norm_metric_space (scalar_absolute_value_norm R)).
Local Notation L := (real_line_metric R).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation e := (fun j : I => euclidean_rank_one_hom (ex j.1) (ey j.2)).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation A := (GRing.Lmodule.clone R (X->R^o) _).
Local Notation S := (@giusti_ltwo_subspace R X mu hm).
Local Notation F := (subspace_space S).
Local Notation value := (@subspace_val R A S).
Local Notation project := (@giusti_ltwo_field_projection R X I mu hm).
Local Notation Q := (@module_quotient R F (@giusti_ltwo_null_subspace R X mu hm)).
Local Notation dQ := (@giusti_ltwo_quotient_pairing R X mu hm).
Local Notation dF := (@giusti_product_pairing R Q I dQ).
Local Notation hF := (@giusti_product_inner_product R Q I dQ
  (@giusti_ltwo_quotient_inner_product R X mu hm)).
Local Notation dot := (@euclidean_hom_inner_product R m k).

(** Source for [mk2_7_6_gradient_field]: the weak derivative in
    the modified Dirichlet integral of MK2 7.6. It is assembled
    from the actual scalar representatives of the quotient. *)
Definition mk2_7_6_gradient_field (u : {ffun I -> F}) (x : X) : H :=
  giusti_10_61_assemble_gradient (fun i j => value (u (i,j)) x).

Local Notation W := mk2_7_6_gradient_field.
Lemma mk2_7_6_gradient_field_entry u (x : X) (i : 'I_m) (j : 'I_k) : W u x (ex i) j = value (u (i,j)) x.
Proof. exact: giusti_10_61_assembled_gradientE. Qed.

Theorem mk2_7_6_gradient_field_measurable u :
  is_measure_measurable_function mu (partial_function_total (fun x => (W u x : HT))).
Proof.
have hbasis := @hom_rank_one_baseP R (R_n R m) (R_n R k) m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have [D [hCount hDense]] := @finite_norm_metric_separable R H NH GH _ _ hbasis.
have hTerm i : is_measurable_normed_function mu
    (partial_function_total (fun x => (value (u i) x *: e i : HT))).
  apply: (@separable_target_measurable_normed R X H NH GH D mu hm _ hCount hDense).
  have hLp := @subspace_valP R A S (u i).
  have hCoord := @measurable_total_borel_postcomposition R X ST L mu hm
    (value (u i)) (fun z=> (z:L)) hLp.2.1
    (continuous_borel_function (@scalar_norm_to_line_continuous R)).
  exact: (@measurable_total_borel_postcomposition R X L HT mu hm
    (value (u i)) (fun z=>z*:e i) hCoord
    (continuous_borel_function (@real_norm_metric_scalar_orbit_continuous R H NH GH (e i)))).
have hSum (s : seq I) : is_measurable_normed_function mu
    (partial_function_total (fun x => (\sum_(i<-s) value (u i) x*:e i : HT))).
  elim: s=> [|i s ih].
  - have hZero : (fun x : X => (\sum_(i<-[::]) value (u i) x*:e i : H)) = (fun _=>0).
      by apply: funext=> x; rewrite big_nil.
    rewrite hZero.
    exact: (@measurable_normed_total_constant R X H NH GH mu hm 0).
  have hCons : (fun x : X => (\sum_(j<-i::s) value (u j) x*:e j : H)) =
      (fun x => value (u i) x*:e i+\sum_(j<-s) value (u j) x*:e j).
    by apply: funext=> x; rewrite big_cons.
  rewrite hCons.
  exact: (@measurable_normed_total_add R X H NH GH mu hm _ _ (hTerm i) ih).
have eW : W u = (fun x => \sum_(i : I) value (u i) x*:e i).
  apply: funext=> x.
  rewrite {1}(elliptic_coordinate_hom_expansion (W u x)).
  by apply: eq_bigr=> [[i j]] _; rewrite mk2_7_6_gradient_field_entry.
rewrite eW.
exact: (hSum (index_enum I)).1.
Qed.

Theorem mk2_7_6_gradient_field_pairing u v :
  is_measure_integral mu (real_total_integrand (fun x=> dot (W u x) (W v x)))
    (dF (project u) (project v))%:E.
Proof.
have hEq : (fun x=> dot (W u x) (W v x)) =
    (fun x=> \sum_(j : I) value (u j) x*value (v j) x).
  apply: funext=> x.
  rewrite /W giusti_10_61_gradient_pairing.
  by apply: eq_bigr=> [[i j]] _; rewrite giusti_10_61_assembled_gradientE.
by rewrite hEq; exact: giusti_ltwo_field_pairing_integral.
Qed.

Corollary mk2_7_6_gradient_field_square u :
  is_measure_integral mu (real_total_integrand (fun x => (NH (W u x))^+2))
    ((inner_norm hF (project u))^+2)%:E.
Proof.
have e : (fun x => (NH (W u x))^+2) = (fun x => dot (W u x) (W u x)).
  by apply: funext=> x; rewrite inner_norm_sqr.
by rewrite e inner_norm_sqr; exact: mk2_7_6_gradient_field_pairing.
Qed.
Lemma mk2_7_6_gradient_field_linear t u v x : W (u+t*:v) x = W u x+t*:W v x.
Proof.
rewrite [LHS]elliptic_coordinate_hom_expansion
  [W u x in RHS]elliptic_coordinate_hom_expansion [W v x in RHS]elliptic_coordinate_hom_expansion.
rewrite scaler_sumr -big_split.
apply: eq_bigr=> [[i j]] _.
by rewrite !mk2_7_6_gradient_field_entry !ffunE linearD linearZ
  /= scalerDl scalerA.
Qed.

Lemma mk2_7_6_gradient_field_projection_linear t u v :
  project (u+t*:v) = project u+t*:project v.
Proof.
apply/ffunP=> i.
by rewrite /giusti_ltwo_field_projection !ffunE linearD linearZ.
Qed.

Theorem mk2_7_6_gradient_field_almost_equal u v :
  project u = project v -> measure_almost_everywhere mu [set x | W u x = W v x].
Proof.
move=> hUV.
have hEq i : measure_almost_everywhere mu [set x | value (u i) x = value (v i) x].
  have he := congr1 (fun w : {ffun I -> Q} => w i) hUV.
  rewrite /giusti_ltwo_field_projection !ffunE /= in he.
  have hz : finite_total_scalar_lp_norm mu (2:R)%:E (value (u i-v i)) = 0 :=
    (@quotient_projection_eq R F (@giusti_ltwo_null_subspace R X mu hm) _ _).1 he.
  have hLp := @subspace_valP R A S (u i-v i).
  have hzE : total_scalar_lp_norm mu (2:R)%:E (value (u i-v i)) = 0.
    by rewrite -(@finite_total_scalar_lp_norm_exact R X mu hm (2:R)%:E _ hLp) hz.
  have h := @total_scalar_lp_zero_norm_almost_zero R X mu hm (2:R)%:E _ hLp hzE.
  apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ h)=> x hx.
  move: hx; change (value (u i-v i) x = 0 -> value (u i) x = value (v i) x).
  by rewrite linearB /=; move/subr0_eq.
have hAll := @measure_almost_everywhere_countable R X I mu hm setT
  (fun i => [set x | value (u i) x = value (v i) x]) (countableP _)
  (fun i _ => hEq i).
apply: (@measure_almost_everywhere_mono R X mu hm _ _ _ hAll)=> x hx.
change (W u x = W v x).
rewrite [LHS]elliptic_coordinate_hom_expansion [RHS]elliptic_coordinate_hom_expansion.
apply: eq_bigr=> [[i j]] _.
by rewrite !mk2_7_6_gradient_field_entry (hx (i,j) Logic.I).
Qed.
End GradientFields.
