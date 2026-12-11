(** Federer (1969), 4.3.1, p. 435: the top-degree action used to define
    T restricted f^# phi.  By 4.1.18, p. 376, every flat current Q in
    F_n(R^n) is L^n wedge xi for an L^n summable n-vectorfield xi with
    compact support.  For a bounded Baire form phi of degree n on R^n
    the number integral <xi, phi> dL^n does not depend on the choice
    of xi; it is the value [map_slice_top_action Q phi] below.  This
    file proves its existence, independence, linearity in Q, the bound
    |integral <xi, phi> dL^n| <= sup ||phi|| M(Q), and agreement with
    Q(phi) for test forms phi. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws
  InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading AlternatingForms AlternatingPairing
  PairingLinear
  ContinuousDualUP CurrentDomain CurrentSpaces CurrentCoefficientNorms
  CurrentCoefficientCompleteness CurrentMultivectorDual MultivectorDualUP
  MultivectorDualSealed CurrentDensityAction CurrentDensityArithmetic
  CurrentMassSealed FlatCurrentsUP CurrentTopFlatDensity
  CompactSummableMultivectors CompactSummableMultivectorLinear
  CompactSummableMultivectorAmbient CompactSummableFullCurrentAction
  CompactSummableAmbientFieldRepresentative CharacteristicCurrentDifferenceMass
  CompactSummableFieldUP CompactSummableFieldSealed CompactSummableFieldLaws
  CompactSummableFieldIntegral CompactSummableFieldFinitePrefix
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  BaireFunctions BaireBorel MeasurableIdentityCriterion MeasurableTotalBasic
  MeasurableNormedFunctionUP CurrentDensityNormMeasurable
  WeakEvaluationMeasurableCoordinates IntegrableCompactDualPairing
  MeasureUP MeasurableFunctionUP MeasureIntegralUP SummableRealFunctionUP
  RealMetricBackground OpenFamilyTopologyMathcomp
  PartialFunctionUP PartialFunctionBasic
  MeasureIntegralUniqueness MeasureSplit SummableRealArithmetic
  CurrentMassFiniteAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section MapSliceTopAction.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation V:=(exterior_power Y n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation WA:=(@CompactSummableField.space R YT V VN hVN Leb hLeb).
Local Notation value:=(@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation size:=(@compact_summable_field_size R YT V VN hVN Leb hLeb).
Local Notation C:=(@current_space R h2 n Full hFull n).
Local Notation M:=(@CurrentMass.value R h2 n n Full hFull).
Local Notation ed:=(@MultivectorDual.evaluation R Y n).
Local Notation density f Q:=
  (@is_current_density_action R h2 n n Leb (value f) Q).
Local Notation pair f phi:=
  (real_total_integrand (fun y=>pairing (value f y) (phi y))).

(** Source for [is_map_slice_bounded_baire_form]: "any bounded Baire
    form phi of degree n on R^n", Federer 4.3.1, p. 435.  Definition:
    phi is a Baire function with values in the comass-normed n-forms
    (4.1.6, p. 351) and its comass is bounded by a real number. *)
Definition is_map_slice_bounded_baire_form (phi:Y->A):Prop:=
  @is_baire_function R YT (real_norm_metric_space hAN)
    (fun y:YT=>(phi y:real_norm_metric_space hAN)) /\
  exists B:R,0<=B /\ forall y,AN (phi y)<=B.

(** Source for [map_slice_baire_form_measurable]: a Baire form is
    L^n measurable, Federer 4.3.1, p. 435, through 2.2.15, p. 70, and
    the Borel regularity of L^n.  Supporting lemma. *)
Lemma map_slice_baire_form_measurable (phi:Y->A):
  @is_baire_function R YT (real_norm_metric_space hAN)
    (fun y:YT=>(phi y:real_norm_metric_space hAN))->
  is_measure_measurable_function Leb
    (partial_function_total (fun y:YT=>(phi y:real_norm_metric_space hAN))).
Proof.
move=>hPhi.
have hIdentity:=(@measurable_identity_iff_open_sets R YT Leb hLeb).2
  (fun B hB=>@euclidean_distribution_measure_open R n B hB).
exact:(@measurable_total_borel_postcomposition R YT YT
  (real_norm_metric_space hAN) Leb hLeb id phi hIdentity
  (baire_function_borel hPhi)).
Qed.

(** Source for [map_slice_density_coordinates_measurable]: each
    coordinate <xi(y), a> of a member xi of Omega_n(R^n) is L^n
    measurable, supporting the integral in Federer 4.3.1, p. 435. *)
Lemma map_slice_density_coordinates_measurable (f:WA) (a:A):
  is_measure_measurable_function Leb
    (partial_function_total (fun y:YT=>(ed (value f y) a:real_line_metric R))).
Proof.
have hMeas:=(@compact_summable_field_measurable R YT V VN hVN Leb hLeb f).1.
have hWeak:=@current_density_weak_topology_measurable R h2 n n YT Leb hLeb
  (value f) hMeas.
exact:(@weak_evaluation_measurable_coordinates R YT A V (fun a y=>ed a y)
  (@current_multivector_weak_opens R n n) (@current_multivector_weak_laws R n n)
  Leb hLeb (value f) hWeak a).
Qed.

(** Source for [map_slice_density_pairing_integral]: for xi in
    Omega_n(R^n) and a Baire form phi with ||phi|| <= B the integral
    of <xi, phi> with respect to L^n exists, and its absolute value
    is at most B integral ||xi|| dL^n, Federer 4.3.1, p. 435.
    Supporting lemma, from 4.1.1, p. 346. *)
Theorem map_slice_density_pairing_integral (f:WA) (phi:Y->A) (B:R):
  @is_baire_function R YT (real_norm_metric_space hAN)
    (fun y:YT=>(phi y:real_norm_metric_space hAN))->
  0<=B->(forall y,AN (phi y)<=B)->
  exists c:R,is_measure_integral Leb (pair f phi) c%:E /\ `|c|<=B*size f.
Proof.
move=>hPhi hB hBound.
have hSize:=@compact_summable_field_size_integral R YT V VN hVN Leb hLeb f.
have hSizeS:is_measure_integral Leb (real_total_integrand
    (fun y=>if pselect (@setT YT y) then VN (value f y) else 0))
    (size f)%:E.
  have->:(fun y=>if pselect (@setT YT y) then VN (value f y) else 0)=
      (fun y=>VN (value f y)).
    by apply:funext=>y;case:pselect=>// hy;case:(hy I).
  exact:hSize.
have[c [hc hcBound]]:=@integrable_compact_dual_pairing R YT A AN hAN V ed VN
  (@current_multivector_continuous_dual R h2 n n) Leb hLeb
  (@current_form_separable R h2 n n) (value f)
  (map_slice_density_coordinates_measurable f) setT phi B (size f)
  (measure_measurable_whole hLeb) (map_slice_baire_form_measurable hPhi)
  (fun y hy=>False_ind _ (hy I)) hB (fun y _=>hBound y) hSizeS.
exists c;split;last exact:hcBound.
have->:(fun y=>pairing (value f y) (phi y))=(fun y=>ed (value f y) (phi y)).
  by apply:funext=>y;rewrite (MultivectorDual.laws (value f y) (phi y)).
exact:hc.
Qed.

(** Source for [map_slice_top_density_exists]: "4.1.18 implies that
    f#(T restricted psi) = L^n wedge xi_psi for some L^n summable
    n-vectorfield xi_psi on R^n", Federer 4.3.1, p. 435.  Every flat
    current in F_n(R^n) is the Lebesgue current of a member of
    Omega_n(R^n), 4.1.18, p. 376. *)
Theorem map_slice_top_density_exists (Q:C):
  @is_flat_current R h2 n n Full hFull Q->exists f:WA,density f Q.
Proof.
move=>hQ.
have[xi hXi]:=(@current_top_flat_density R h2 n Full hFull Q).1 hQ.
have[f [hValue _]]:=@compact_summable_ambient_field_representative R h2 n n xi.
exists f;rewrite hValue hXi.
exact:(@compact_summable_full_current_action R h2 n n xi).
Qed.

(** Source for [map_slice_top_density_mass]: M(L^n wedge xi) =
    integral ||xi|| dL^n, Federer 4.1.18, p. 375, as used in
    4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_top_density_mass (f:WA) (Q:C):density f Q->M Q=(size f)%:E.
Proof. exact:(@compact_summable_ambient_density_mass R h2 n n f Q). Qed.

(** Source for [map_slice_top_action]: the number integral <xi, phi>
    dL^n with f#(T restricted psi) = L^n wedge xi, Federer 4.3.1,
    p. 435.  Definition: the value of the integral for some density of
    Q; it does not depend on the density, by
    [map_slice_top_action_integral]. *)
Definition map_slice_top_action (Q:C) (phi:Y->A):R:=
  xget 0 [set a:R|exists f:WA,density f Q /\
    is_measure_integral Leb (pair f phi) a%:E].

(** Source for [map_slice_density_zero]: if L^n wedge xi = 0 then
    integral ||xi|| dL^n = 0, Federer 4.1.18, p. 375.  Supporting
    lemma for the independence of the choice of xi in 4.3.1,
    p. 435. *)
Lemma map_slice_density_zero (f:WA):density f 0->size f=0.
Proof.
move=>hf;have hM:=map_slice_top_density_mass hf.
rewrite (@current_mass_zero R h2 n n Full hFull) in hM.
by case:hM=>->.
Qed.

(** Source for [map_slice_density_difference]: two densities of the
    same current differ by a density of the zero current, Federer
    4.1.18, p. 375.  Supporting lemma for 4.3.1, p. 435. *)
Lemma map_slice_density_difference (f g:WA) (Q:C):
  density f Q->density g Q->density (f-g) 0.
Proof.
move=>hf hg.
have hNeg:=@current_density_scaled_action R h2 n n Leb hLeb (value g) Q (-1) hg.
have hSum:=@current_density_sum_action R h2 n n Leb hLeb (value f)
  (fun y=>(-1)*:value g y) Q ((-1)*:Q) hf hNeg.
rewrite scaleN1r subrr in hSum.
have hValue:value (f-g)=(fun y=>value f y+(-1)*:value g y).
  apply:funext=>y.
  rewrite (@compact_summable_field_value_subtract R YT V VN hVN Leb hLeb f g).
  by rewrite /= scaleN1r.
by rewrite hValue.
Qed.

(** Source for [map_slice_top_action_integral]: for every L^n
    summable xi with Q = L^n wedge xi, integral <xi, phi> dL^n equals
    the chosen value, Federer 4.3.1, p. 435.  This is the
    independence of the choice of xi_psi implicit in the definition of
    T restricted f^# phi. *)
Theorem map_slice_top_action_integral (Q:C) (phi:Y->A) (f:WA):
  is_map_slice_bounded_baire_form phi->density f Q->
  is_measure_integral Leb (pair f phi) (map_slice_top_action Q phi)%:E.
Proof.
move=>[hPhi [B [hB hBound]]] hf.
have hSome:exists a:R,exists g:WA,density g Q /\
    is_measure_integral Leb (pair g phi) a%:E.
  have[c [hc _]]:=map_slice_density_pairing_integral f hPhi hB hBound.
  by exists c,f.
have[g [hg hgInt]]:=xgetPex 0 hSome.
rewrite -/(map_slice_top_action Q phi) in hgInt.
have[c [hc _]]:=map_slice_density_pairing_integral f hPhi hB hBound.
have[d [hd hdBound]]:=map_slice_density_pairing_integral (f-g) hPhi hB hBound.
rewrite (map_slice_density_zero (map_slice_density_difference hf hg))
  mulr0 normr_le0 in hdBound.
move/eqP:hdBound=>hd0;rewrite hd0 in hd.
suff->:map_slice_top_action Q phi=c by [].
have hDiff:=@real_total_integral_subtract R YT Leb hLeb
  (fun y=>pairing (value f y) (phi y)) (fun y=>pairing (value g y) (phi y))
  c (map_slice_top_action Q phi) hc hgInt.
have hEq:(fun y=>pairing (value f y) (phi y)-pairing (value g y) (phi y))=
    (fun y=>pairing (value (f-g) y) (phi y)).
  apply:funext=>y.
  rewrite (@compact_summable_field_value_subtract R YT V VN hVN Leb hLeb f g).
  by rewrite /= -!pairing_leftE linearB.
rewrite hEq in hDiff.
have hUnique:=measure_integral_unique hDiff hd.
by case:hUnique=>/eqP;rewrite subr_eq0=>/eqP->.
Qed.
(** Source for [map_slice_top_action_test]: for a test form phi in
    D^n(R^n), integral <xi, phi> dL^n = (L^n wedge xi)(phi), so the
    right side of the definition of T restricted f^# phi equals
    (-1)^(n(m-n)) [f#(T restricted psi)](phi), Federer 4.3.1, p. 435.
    Supporting lemma. *)
Theorem map_slice_top_action_test (Q:C)
    (phi:@current_test_space R h2 n Full hFull n):
  @is_flat_current R h2 n n Full hFull Q->
  map_slice_top_action Q (@current_test_value R h2 n Full hFull n phi)=
    @current_value R h2 n Full hFull n Q phi.
Proof.
move=>hQ.
have[f hf]:=map_slice_top_density_exists hQ.
have hSome:exists a:R,exists g:WA,density g Q /\
    is_measure_integral Leb
      (pair g (@current_test_value R h2 n Full hFull n phi)) a%:E.
  by exists (@current_value R h2 n Full hFull n Q phi),f;split;[|exact:hf phi].
have[g [hg hgInt]]:=xgetPex 0 hSome.
rewrite -/(map_slice_top_action Q _) in hgInt.
by case:(measure_integral_unique hgInt (hg phi)).
Qed.

(** Source for [map_slice_top_action_bound]: |integral <xi, phi> dL^n|
    <= B M(L^n wedge xi) whenever ||phi(y)|| <= B for all y, Federer
    4.3.1, p. 436, the estimate behind M(T restricted f^# phi) <
    infinity.  Supporting lemma. *)
Theorem map_slice_top_action_bound (Q:C) (phi:Y->A) (B:R):
  @is_flat_current R h2 n n Full hFull Q->
  @is_baire_function R YT (real_norm_metric_space hAN)
    (fun y:YT=>(phi y:real_norm_metric_space hAN))->
  0<=B->(forall y,AN (phi y)<=B)->
  exists f:WA,density f Q /\ M Q=(size f)%:E /\
    `|map_slice_top_action Q phi|<=B*size f.
Proof.
move=>hQ hPhi hB hBound.
have[f hf]:=map_slice_top_density_exists hQ.
have hForm:is_map_slice_bounded_baire_form phi by split;[|exists B].
have hTop:=map_slice_top_action_integral hForm hf.
have[c [hc hcBound]]:=map_slice_density_pairing_integral f hPhi hB hBound.
case:(measure_integral_unique hTop hc)=>->.
exists f;split;first exact:hf.
by split;[exact:map_slice_top_density_mass hf|].
Qed.

(** Source for [map_slice_top_action_linear]: the map Q |-> integral
    <xi_Q, phi> dL^n is linear on F_n(R^n), Federer 4.3.1, p. 435;
    hence T restricted f^# phi is linear on D^(m-n)(U).  Supporting
    lemma. *)
Theorem map_slice_top_action_linear (c:R) (Q P:C) (phi:Y->A):
  is_map_slice_bounded_baire_form phi->
  @is_flat_current R h2 n n Full hFull Q->
  @is_flat_current R h2 n n Full hFull P->
  map_slice_top_action (c*:Q+P) phi=
    c*map_slice_top_action Q phi+map_slice_top_action P phi.
Proof.
move=>hPhi hQ hP.
have[f hf]:=map_slice_top_density_exists hQ.
have[g hg]:=map_slice_top_density_exists hP.
have hSum:=@current_density_sum_action R h2 n n Leb hLeb
  (fun y=>c*:value f y) (value g) (c*:Q) P
  (@current_density_scaled_action R h2 n n Leb hLeb (value f) Q c hf) hg.
have hValue:value (c*:f+g)=(fun y=>c*:value f y+value g y).
  apply:funext=>y.
  rewrite (@compact_summable_field_value_add R YT V VN hVN Leb hLeb (c*:f) g).
  by rewrite (@compact_summable_field_value_scale R YT V VN hVN Leb hLeb c f).
have hDensity:density (c*:f+g) (c*:Q+P) by rewrite hValue.
have hI:=map_slice_top_action_integral hPhi hDensity.
have hIf:=real_total_integral_scale hLeb c
  (map_slice_top_action_integral hPhi hf).
have hIg:=map_slice_top_action_integral hPhi hg.
have hAdd:=real_total_integral_add hLeb hIf hIg.
have hEq:(fun y=>c*pairing (value f y) (phi y)+pairing (value g y) (phi y))=
    (fun y=>pairing (value (c*:f+g) y) (phi y)).
  apply:funext=>y;rewrite hValue /=.
  by rewrite -!pairing_leftE linearD linearZ.
rewrite hEq in hAdd.
by case:(measure_integral_unique hI hAdd).
Qed.
End MapSliceTopAction.
