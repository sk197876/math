(** Federer (1969), 4.1.30, p. 388:
    the zero-dimensional coarea fibre integral
    is the pairing of the full
    original vector fibre sum with the
    actual target form. Finite nonzero fibres
    come from the preceding coarea theorem;
    no point outside W is discarded
    before its original zero value is proved. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import MeasureIntegralGraphEquivalence SummableRealFunctionUP
  Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric ExteriorGrading AlternatingForms AlternatingPairing
  PartialFunctionUP PartialFunctionBasic PartialFunctionPostcomposition
  PartialFunctionSourceRestriction PartialFunctionExtensionUP PartialZeroExtension
  PartialMappingMultiplicity PartialFibreNumericalSum ParameterizedIntegral
  MeasureUP MeasureIntegralUP MeasureSubsetIntegral HausdorffMeasure
  HausdorffClosedCoverAgreement
  HausdorffCountingMeasure TopologicalBorel FiniteExceptionalBorel
  BorelRegularMeasureUP RectifiableCoareaIntegrands NumericalSum
  NumericalSumValues NumericalSumZeroOffSet FiniteRealFibreSums
  CurrentAreaFibreSumUP CurrentRectifiableNormalisedImageSealed
  CurrentRectifiablePairingQuotientSealed CurrentRectifiablePairingQuotientLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_rectifiable_original_coarea_fibre_value]: the
    full-fibre sum in 4.1.30, p. 388,
    agrees with the preceding weighted-coarea
    fibre integral. The hypotheses are exact
    pointwise properties later derived almost everywhere;
    no integrability premise on the target
    fibre is assumed. *)
Theorem current_rectifiable_original_coarea_fibre_value
    (R:realType) n nu m (W:set (R_n R n))
    (G:R_n R n->R_n R nu)
    (xi:R_n R n->exterior_power (R_n R n) m)
    (k:R_n R nu->A_m (R_n R nu) R^o m)
    (r:R_n R n->R) (y:R_n R nu)
    (eta:exterior_power (R_n R nu) m):
  is_partial_function_total_extension
    (@CurrentRectifiablePairingQuotient.value R n nu m W G xi k)
    (fun x=>(r x)%:E)->
  (forall x,~W x->r x=0)->
  finite_set [set x|W x /\ G x=y]->
  @is_current_area_fibre_sum R (R_n R n) nu m G
    (@CurrentRectifiableNormalisedImage.value R n nu m W G xi) y eta->
  partial_function_graph
    (rectifiable_coarea_fibre_integral m m
      (partial_function_source_restrict W (partial_function_total G))
      (partial_function_source_restrict W (real_total_integrand r))) y
    (pairing eta (k y))%:E.
Proof.
move=>hExtension hOutside hFinite hEta.
pose X:=inner_metric_space (@euclidean_inner_productP R n).
pose D:set X:=[set x|G x=y].
pose A:set X:=[set x|W x /\ G x=y].
pose u:=@CurrentRectifiableNormalisedImage.value R n nu m W G xi.
have[w [hW hSum]]:=(@partial_fibre_numerical_sum_graph R X (R_n R nu) G
  (@current_area_fibre_pairing_integrand R X nu m u (k y)) y
  (pairing eta (k y))%:E).1 (hEta (k y)).
have hNumeric:numerical_sum D (fun x=>(r x)%:E)=Some (pairing eta (k y))%:E.
  have hSame:numerical_sum D w=numerical_sum D (fun x=>(r x)%:E).
    apply:numerical_sum_ext=>x hx.
    have[v [hV hPair]]:=hW x hx.
    have hQ:=@current_rectifiable_pairing_quotient_normalised_value
      R n nu m W G xi k x v hV.
    have hValue:(r x)%:E=(pairing v (k (G x)))%:E:=hExtension x _ hQ.
    rewrite hx in hValue.
    exact:eq_trans (esym hPair) (esym hValue).
  by rewrite -hSame.
have hRestricted:numerical_sum D (fun x=>(r x)%:E)=
    numerical_sum A (fun x=>(r x)%:E).
  have hSet:D `&` W=A.
    by apply/seteqP;split=>x [hFirst hSecond];split.
  rewrite -hSet;apply:numerical_sum_zero_off_set=>x _ hNotW.
  by rewrite (hOutside x hNotW).
have[F hF]:=finite_fsetP.1 hFinite.
have hAF : A = [set x : X | x \in F] := hF.
have hPair:(\sum_(x<-F) r x)=pairing eta (k y).
  rewrite hRestricted hAF (finite_real_numerical_sum F r) in hNumeric.
  exact: (congr1 (fun s : option (\bar R) => fine (odflt 0%E s)) hNumeric).
pose H0:=@hausdorff_measure R X 0%N.
pose hH0:=@hausdorff_measure_is_measure R X 0%N.
have hAtoms (x : X) : x \in F -> measure_measurable H0 [set x].
  move=>_;apply:(borel_regular_borel_measurable hH0
    (@hausdorff_measure_borel_regular R X 0%N)).
  exact (@finite_metric_set_borel R X [set x] (finite_set1 x)).
have hMass (x : X) : x \in F -> H0 [set x] = (1:R)%:E.
  move=>_; exact (@hausdorff_zero_singleton R X x).
have hIntegral:=@finite_unit_atom_subset_integral R X H0 hH0 F r hAtoms hMass.
rewrite hPair -hAF in hIntegral.
rewrite /rectifiable_coarea_fibre_integral subnn.
apply:(parameterized_integral_specification _ _ y _).2.
apply:(@measure_integral_graph_equivalent R X H0 _ _ _ _ hIntegral)=>x t.
have hFibre:partial_mapping_fibre
    (partial_function_source_restrict W (partial_function_total G)) y=A.
  reflexivity.
rewrite hFibre.
case:(pselect (A x))=>hA.
- rewrite !(partial_function_zero_extension_on _ _ _ hA).
  split=>hValue.
  + split;first exact:hA.1;exact:hValue.
  + exact:hValue.2.
- by rewrite !(partial_function_zero_extension_off _ _ _ hA).
Qed.
