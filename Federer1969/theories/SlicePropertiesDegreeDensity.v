(** Federer (1969), 4.3.2 (6), proof, p. 439: "We deduce (6) from
    4.1.25; whenever psi in D^(m-n)(U) we find that
    (g o f)#(T restricted psi) = g#(L^n ^ xi_psi) = L^n ^ eta_psi with
    eta_psi(z) = sum_(y in g^-1{z}) sign[det Dg(y)] xi_psi(y) for L^n
    almost all z."

    This file proves the part of that sentence which concerns only
    g : R^n -> R^n and an n-vectorfield xi on R^n (no slices yet), for
    a Lipschitzian g:
    - slice_degree_density_field: the density eta of 4.1.25 (with
      H^n = L^n) has a representative w in the compact summable space
      of 4.1.18 with g#(L^n ^ xi) = L^n ^ w;
    - slice_degree_density_fibre: for L^n almost all z, every point y
      of g^-1{z} is a point of differentiability of g, and
      <w(z), a> = sum_(y in g^-1{z}) sign[det Dg(y)] <xi(y), a> for
      every n-covector a (2.1.1 numerical sum over the whole fibre).

    Recorded proof details: 4.1.25 is stated in the library for
    Lipschitzian maps; the reduction of the locally Lipschitzian g of
    (6) is made in SlicePropertiesDegreeLocal.v.  The identity
    J^-1 (wedge_n Dg(y)) xi(y) = sign[det Dg(y)] xi(y) for n-vectors is
    top_degree_normalised_determinant (4.1.26, p. 383).  The compact
    carrier of the representative is g(spt xi). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  ExteriorGrading ExteriorDeterminant AlternatingForms AlternatingIsomorphism
  AlternatingPairing PairingLinear CurrentSpaces CurrentDomain
  CurrentDensityAction CurrentCoefficientNorms CurrentVectorSpaces
  CompactSummableMultivectors CompactSummableMultivectorDensity
  CompactSummableMultivectorAmbient CompactSummableFieldUP
  CompactSummableFieldSealed CompactSummableFieldLaws
  CompactSummableFieldRepresentation
  CurrentLipschitzLebesgueActionDensity EuclideanLebesgueDimensions
  EuclideanHausdorffLebesgue HausdorffMeasure LipschitzUP LipschitzBasic
  MetricLocalLipschitzContinuity
  CurrentFlatLipschitzPushforwardSealed MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  ExtendedRealOrderTopology
  MeasureLpMembershipUP SummableRealFunctionUP PartialFunctionUP
  PartialFunctionBasic PartialFunctionPostcomposition
  PartialFunctionExtensionUP PartialFibreNumericalSum NumericalSum
  CurrentAreaNormalisedImageUP CurrentAreaNormalisedImageSealed
  CurrentAreaFibreSumUP CurrentAreaFibreSumZero CurrentAreaFibreDensityUP
  CurrentAreaFibreDensitySealed CurrentAreaFibreDensityDomain
  CurrentAreaFibreDensitySummable CurrentLipschitzHausdorffAction
  TopDegreeNormalisedDeterminant FiniteExteriorPowers EuclideanLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceDegreeDensity.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation Y:=(R_n R n).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation V:=(exterior_power Y n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation A:=(A_m Y R^o n).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation H:=(@hausdorff_measure R YI n).
Local Notation WF:=(@compact_summable_multivector_space R h2 n n Full hFull).
Local Notation WA:=(@CompactSummableField.space R YT V VN hVN Leb hLeb).
Local Notation fval:=(@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation top:=(e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation coordinate:=(@top_coordinate R h2 n Y
  (@coordinate_basis R n) (@coordinate_basisP R n)).
Variable g:Y->Y.
Hypothesis hLip:@is_metric_lipschitz R YI YI setT g.
Variable xi:WF.
Local Notation raw:=
  (@compact_summable_multivector_ambient_value R h2 n n Full hFull xi).
Local Notation u:=(@CurrentAreaNormalisedImage.value R n n g raw).
Local Notation eta:=(@CurrentAreaFibreDensity.value R h2 Y n n g u).
Local Notation hLocal:=(@metric_lipschitz_is_local R YT YT setT g hLip).
Local Notation hImage:=(fun (y:Y) (_:True)=>Logic.I).
Local Notation Q:=(@CurrentFlatLipschitzPushforward.value R h2 n n n
  Full Full hFull hFull g hImage hLocal
  (@compact_summable_multivector_current R h2 n n Full hFull xi)
  (@current_lipschitz_lebesgue_action_density_flat R h2 n n Full hFull xi)).

(** Source for [slice_degree_hausdorff_lebesgue]: H^n = L^n on R^n
    (2.10.35, p. 197), used with 4.1.25 in the proof of Federer 4.3.2
    (6), p. 439.  Supporting lemma. *)
Lemma slice_degree_hausdorff_lebesgue:H=Leb.
Proof.
apply:funext=>B;exact:(@euclidean_hausdorff_spherical_lebesgue R n B).1.
Qed.

(** Source for [slice_degree_density_carrier]: the density eta of
    4.1.25, p. 383, vanishes off the compact set g(spt xi), as needed
    for g#(L^n ^ xi_psi) = L^n ^ eta_psi in the proof of Federer
    4.3.2 (6), p. 439.  Supporting lemma (a recorded proof detail). *)
Lemma slice_degree_density_carrier:exists K:set YT,compact K /\
  forall y (v:V),partial_function_graph eta y v->~K y->v=0.
Proof.
have[C [hC [_ hOff]]]:=
  @compact_summable_multivector_ambient_carrier R h2 n n Full hFull xi.
exists (g @` C);split.
  apply:continuous_compact=>//;apply:continuous_subspaceT.
  exact:(metric_local_lipschitz_continuous_whole hLocal).
move=>y v hv hy.
have hSum:=(@CurrentAreaFibreDensity.laws R h2 Y n n g u y v).1 hv.
apply:(current_area_fibre_sum_zero h2 hSum)=>x w hx hw.
have[D [_ [_ hCoef]]]:=(@CurrentAreaNormalisedImage.laws R n n g raw x w).1 hw.
have hRaw:raw x=0 by apply:hOff=>hCx;apply:hy;exists x.
rewrite -hCoef /current_area_normalised_image_coefficient hRaw linear0.
exact:scaler0.
Qed.

(** Source for [slice_degree_density_field]: "g#(L^n ^ xi_psi) = L^n
    ^ eta_psi", proof of Federer 4.3.2 (6), p. 439, from 4.1.25,
    p. 383, with a representative of eta_psi in the compact summable
    space of 4.1.18, p. 375.  Supporting lemma. *)
Lemma slice_degree_density_field:exists w:WA,
  is_partial_function_total_extension eta (fval w) /\
  @is_current_density_action R h2 n n Leb (fval w) Q.
Proof.
have hHL:=slice_degree_hausdorff_lebesgue.
have[K [hK hOff]]:=slice_degree_density_carrier.
have hL1:=@current_area_fibre_density_lone R h2 n n xi g hLip.
rewrite hHL in hL1;have[_ [hMeas [hFin _]]]:=hL1.
have[w [hExt _]]:=@compact_summable_partial_field_representative R YT V VN
  hVN Leb hLeb eta hMeas hFin K hK hOff.
exists w;split=>//.
have hAct:=@current_lipschitz_hausdorff_action R h2 n n xi g hLip (fval w) hExt.
by rewrite hHL in hAct.
Qed.

(** Source for [slice_degree_density_fibre]: "eta_psi(z) =
    sum_(y in g^-1{z}) sign[det Dg(y)] xi_psi(y) for L^n almost all
    z", proof of Federer 4.3.2 (6), p. 439, from 4.1.25, p. 383, and
    the top-degree determinant identity of 4.1.26, p. 383, paired with
    an n-covector a.  Supporting theorem. *)
Theorem slice_degree_density_fibre (w0:Y->V) (a:A):
  is_partial_function_total_extension eta w0->
  measure_almost_everywhere Leb [set z|exists v:Y->\bar R,
    (forall y,g y=z->exists D:Hom Y Y,has_norm_differential NY NY Full g y D /\
      v y=(Num.sg (@euclidean_det R n (hom_as_linear D))*
        pairing (raw y) a)%:E) /\
    numerical_sum [set y|g y=z] v=Some (pairing (w0 z) a)%:E].
Proof.
move=>hW.
have hMass:exists c:R,is_measure_integral Leb (partial_function_total
    (fun x=>((VN (raw x))%:E:extended_real_line R))) c%:E.
  exists (@compact_summable_multivector_size R h2 n n Full hFull xi).
  apply:(measure_integral_graph_equivalent _
    (@compact_summable_multivector_ambient_integral R h2 n n Full hFull xi)).
  move=>x z;exact:real_total_integrand_graph.
have hDom:=@current_area_fibre_density_conull_domain R h2 n n g raw hLip hMass.
rewrite slice_degree_hausdorff_lebesgue in hDom.
apply:(measure_almost_everywhere_mono hLeb _ hDom)=>z [e he].
have hSum:=(@CurrentAreaFibreDensity.laws R h2 Y n n g u z e).1 he.
have[v [hOn hValue]]:=(partial_fibre_numerical_sum_graph _ _ _ _).1 (hSum a).
exists v;split;last by rewrite (hW z e he).
move=>y hy;have[uv [huv hv]]:=hOn y hy.
have[D [hD [_ hCoef]]]:=
  (@CurrentAreaNormalisedImage.laws R n n g raw y uv).1 huv.
exists D;split=>//.
rewrite -hv -hCoef;congr (_%:E).
have hTop:=@top_expansion R h2 n Y (@coordinate_basis R n)
  (@coordinate_basisP R n) (raw y).
move:(coordinate (raw y)) hTop=>c hTop.
have->:current_area_normalised_image_coefficient raw y D=
    current_area_normalised_image_coefficient (fun _=>c*:top) y D.
  by rewrite /current_area_normalised_image_coefficient hTop.
rewrite top_degree_normalised_determinant hTop -!pairing_leftE !linearZ_LR.
by rewrite [c*_]mulrC -scalerA.
Qed.

End SliceDegreeDensity.
