(** Federer (1969), 4.2.28, p. 434. The isolated degree-zero
    chain coefficient is an integer by 4.2.27 and the finite
    integer point evaluations of 4.1.24. *)
From mathcomp Require Import all_boot all_order all_algebra boolp finmap
  cardinality classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm NormDifferentialUP HilbertFormCompactness
  AlternatingForms AlternatingZero CurrentSpaces CurrentDirac
  CurrentDiracRadonRepresentation CurrentRepresentableLinear
  CurrentSupportAgreement CurrentSupportLinearUnion CurrentSupportNegate
  CurrentSupportGeometry
  CurrentIntegrationCriterion
  CurrentPointEvaluation CurrentNeighbourhoodCutoff
  SmoothFunctionSupport SmoothCompactSet
  IntegralCurrentClassesUP FlatChainLocalisationOpen RectifiableZeroPolyhedral
  IntegralPolyhedralZeroPointAction FiniteIntegerPointActionUP
  VitaliNonmeasurableSet AnalyticChainUP AnalyticChainLocalZeroSupport.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticZeroCoefficient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Variable W : set X.
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Local Notation CT := (@current_space R h2 n W hW 0%N).
Local Notation spt := (@current_support R h2 n W hW 0%N).
Local Notation action := (@current_value R h2 n W hW 0%N).
Local Notation ev := (@current_test_value R h2 n W hW 0%N).
Local Notation tstSpt := (@current_test_support R h2 n 0%N W hW).
Local Notation Rep :=
  (@is_integration_representable_current R h2 n 0%N W hW).
Variable T : CT.
Variable a : X.
Local Notation D := (@dirac_current R h2 n W hW a).

(** Source for [federer_4_2_28_local_decomposition_zero]:
    the degree-zero local block in Federer 4.2.28, p. 434
    is the signed point current with an actual integral
    coefficient. *)
Theorem federer_4_2_28_local_decomposition_zero :
  @is_analytic_chain R h2 n W hW 0%N T -> spt T a ->
  exists (O : set X) (k : int), @open XT O /\ O a /\ O `<=` W /\
    spt (T - k%:~R *: D) `<=` W `\` O.
Proof.
move=> hT ha.
have [hTIF _ _] := hT.
have haW : W a := ha.1.
have [O [c [hO [haO [hOW hCompare]]]]] :=
  @analytic_chain_zero_point_germ R h2 n W hW T a hT ha.
have hNoTD : ~ spt (T - c *: D) a.
  move=> hx; exact: (@hCompare a hx).2 haO.
have [Q [hQ hNoTQ]] := hTIF a haW.
have hNoQD : ~ spt (Q - c *: D) a.
  have e : Q - c *: D = (-1) *: (T-Q) + (T-c*:D).
    by rewrite scaleN1r opprB addrA subrK.
  rewrite e=> hx.
  have [h | h] := @current_support_linear_union R h2 n 0%N W hW
    (-1) (T-Q) (T-c*:D) a hx.
  - exact: hNoTQ h.
  exact: hNoTD h.
have hRepD := @current_dirac_representable R h2 n W hW a haW.
have hRepD' : Rep (c *: D).
  have h := @represented_current_linear R h2 n 0%N W hW c D 0
    hRepD (@represented_current_zero R h2 n 0%N W hW).
  by rewrite addr0 in h.
have [r [hr [Z [[K hZ] hAway]]]] :=
  @flat_chain_localisation_open R h2 n W hW 0%N Q (c*:D) a hQ hRepD'
    haW hNoQD.
have hNoQZ : ~ spt (Q-Z) a.
  move=> hx; have h := hAway a hx.
  rewrite subrr (real_seminorm_zero hNX.1) in h.
  by move: hr; rewrite ltNge h.
have hNoTZ : ~ spt (T-Z) a.
  have e : T-Z = (1:R)*:(T-Q)+(Q-Z) by rewrite scale1r addrA subrK.
  rewrite e=> hx.
  have [h | h] := @current_support_linear_union R h2 n 0%N W hW
    1 (T-Q) (Q-Z) a hx.
  - exact: hNoTQ h.
  exact: hNoQZ h.
have [B [hB [haB [hBW hAgreeZ]]]] :=
  @current_agreement_near_point R h2 n 0%N W hW T Z a haW hNoTZ.
have [C [hC [haC [hCW hAgreeD]]]] :=
  @current_agreement_near_point R h2 n 0%N W hW T (c*:D) a haW hNoTD.
have hP := (@rectifiable_zero_polyhedral_iff R h2 n W hW K Z).1 hZ.
have [F [hFK hFinite]] :=
  @integral_polyhedral_zero_finite_integer_point_action R h2 n W hW K Z hP.
pose Bad : set XT := [set x | x \in F /\ x <> a].
have hBad : @closed XT Bad.
  apply: (@accessible_finite_set_closed XT).1.
  - exact: hausdorff_accessible (@metric_hausdorff R XT).
  apply: sub_finite_set (finite_fset F).
  by move=> x [hx _].
have haBad : ~ Bad a by move=> [_ h]; exact: h (erefl a).
pose E := B `&` (C `&` ~` Bad).
have hE : @open XT E := openI hB (openI hC (closed_openC hBad)).
have hEW x : E x -> W x by move=> [hx _]; exact: (@hBW x hx).
pose aK := @smooth_compact_singleton R X NX hNX W a haW.
have haE : smooth_compact_carrier aK `<=` E by move=> x ->; do 2 (split=> //).
have [psi [hPsi [V [hV [hKV [hVE hOne]]]]]] :=
  @current_neighbourhood_scalar_cutoff R h2 n W hW aK E hE haE hEW.
have hOneA : ev psi a = @zero_form R X R^o 1 := hOne a (hKV a (erefl a)).
have hInt : @real_integers R (action Z psi).
  apply: (finite_integer_point_action_integrality hFinite) => x hx.
  case: (eqVneq x a)=> [-> | hn].
  - by rewrite hOneA zero_formK; exists 1%Z; rewrite mulr1z.
  have hxBad : Bad x by split=> //; exact/eqP.
  have hxW := smooth_compact_in_domain K x (hFK x hx).
  have hx0 : ev psi x = 0.
    apply: contrapT=> hNonzero.
    have hSupp := @smooth_function_nonzero_in_support R X (A_m X R^o 0%N)
      NX hNX W (@current_test_space R h2 n W hW 0%N) ev psi x hxW hNonzero.
    exact: (@hPsi x hSupp).2.2 hxBad.
  rewrite hx0 linear0; by exists 0%Z; rewrite mulr0z.
have hZvalue : action Z psi = c.
  rewrite -(hAgreeZ psi (fun x hx => (@hPsi x hx).1)).
  rewrite (hAgreeD psi (fun x hx => (@hPsi x hx).2.1)).
  by rewrite current_value_scale dirac_current_evaluation
    hOneA zero_formK mulr1.
rewrite hZvalue in hInt.
have [k ek] := hInt.
exists O, k; split=> //; split=> //; split=> //.
by rewrite -ek.
Qed.
End AnalyticZeroCoefficient.
