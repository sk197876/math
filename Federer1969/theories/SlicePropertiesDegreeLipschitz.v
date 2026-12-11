(** Federer (1969), 4.3.2 (6), pp. 438-439, for a Lipschitzian
    g : R^n -> R^n and one test form psi:
    "<T,g o f,z>(psi) = sum_(y in g^-1{z}) sign[det Dg(y)]
    <T,f,y>(psi) for L^n almost all z."

    Proof, p. 439: "We deduce (6) from 4.1.25; whenever psi in
    D^(m-n)(U) we find that (g o f)#(T restricted psi) = g#(L^n ^
    xi_psi) = L^n ^ eta_psi with eta_psi(z) = sum_(y in g^-1{z})
    sign[det Dg(y)] xi_psi(y) for L^n almost all z, hence
    [T restricted (g o f)^#(E ^ Omega)](psi) = (-1)^(n(m-n))
    integral_E <eta_psi, Omega> dL^n = integral_E sum_(y in g^-1{z})
    sign[det Dg(y)] <T,f,y>(psi) dL^n z for every Borel subset E of
    R^n."

    Recorded proof details: f#(T restricted psi) = L^n ^ xi_psi by
    4.1.18 (current_top_flat_density); (g o f)# = g# f# by 4.1.14
    (current_flat_lipschitz_pushforward_composition); the density of
    g#(L^n ^ xi_psi) and its fibre formula come from
    SlicePropertiesDegreeDensity.v (4.1.25).  Federer's integration
    over Borel sets E followed by differentiation (2.9.8) is replaced
    by the pointwise formula <T,h,z>(psi) = (-1)^(nk) <zeta(z),Omega>
    for L^n almost all z, valid for every density zeta of
    h#(T restricted psi) (federer_4_3_1_slice_limit_formula, which
    contains 2.9.8), applied to h = f and h = g o f.  The fibres of L^n
    almost all z avoid the exceptional set of the formula for f,
    because g maps L^n null sets onto L^n null sets (2.10.11). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  ExteriorDeterminant AlternatingForms AlternatingPairing PairingLinear
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentDensityAction
  FlatCurrentsUP CompactSummableFieldUP CompactSummableFieldSealed
  CompactSummableFieldLaws CompactSummableMultivectors
  CompactSummableMultivectorDensity CompactSummableMultivectorAmbient
  CompactSummableAmbientFieldRepresentative CompactSummableFullCurrentAction
  CurrentTopFlatDensity CurrentLipschitzLebesgueActionDensity
  EuclideanLebesgueDimensions HausdorffMeasure HausdorffLipschitzImages
  LipschitzUP LipschitzBasic MetricLocalLipschitzComposition
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzComposition MeasureUP MeasureAlmostUP
  MeasureAlmostBasic NumericalSum NumericalSumScale EuclideanLinearMaps
  MapSliceTopAction MapSliceImage MapSliceBallForm MapSliceLimitExtension
  MapSliceDefinition MapSliceLocalFlat SlicePropertiesDegreeDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SliceDegreeLipschitz.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation YI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Local Notation V:=(exterior_power Y n).
Local Notation VN:=(@current_vector_mass R h2 n n).
Local Notation hVN:=(@current_vector_mass_real_norm R h2 n n).
Local Notation Leb:=(@euclidean_lebesgue_measure R n).
Local Notation hLeb:=(euclidean_lebesgue_is_measure R n).
Local Notation fval:=(@compact_summable_field_value R YT V VN hVN Leb hLeb).
Local Notation Omega:=(map_slice_volume_form h2 n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable f:X->Y.
Hypothesis hLocal:@is_locally_metric_lipschitz R XT YT U f.
Variable g:Y->Y.
Hypothesis hLip:@is_metric_lipschitz R YI YI setT g.
Local Notation hgLocal:=(@metric_lipschitz_is_local R YT YT setT g hLip).
Local Notation gf:=(fun x:X=>g (f x)).
Local Notation hgf:=(@metric_local_lipschitz_composition R XT YT YT U Full
  f g (fun _ _=>Logic.I) hLocal hgLocal).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation value d:=(@current_value R h2 N U hU d).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation sliceF T hT y:=(@map_slice R h2 N n k U hU f hLocal T hT y).
Local Notation sliceG T hT z:=(@map_slice R h2 N n k U hU gf hgf T hT z).
Local Notation raw xi:=
  (@compact_summable_multivector_ambient_value R h2 n n Full hFull xi).

(** Source for [slice_degree_null_image]: a Lipschitzian map of R^n
    into R^n maps L^n null sets onto L^n null sets (2.10.11, p. 176,
    with H^n = L^n), used tacitly in the proof of Federer 4.3.2 (6),
    p. 439.  Supporting lemma. *)
Lemma slice_degree_null_image (Z:set Y):Leb Z=0->Leb (g @` Z)=0.
Proof.
move=>hZ;have[L [_ hB]]:=hLip.
have h:=@hausdorff_lipschitz_image_bound R YI YI g L n hB Z.
rewrite slice_degree_hausdorff_lebesgue hZ mule0 in h.
by apply/eqP;rewrite eq_le h (measure_nonnegative hLeb).
Qed.

(** Source for [slice_degree_lipschitz_value]: "<T,g o f,z> =
    sum_(y in g^-1{z}) sign[det Dg(y)] <T,f,y> for L^n almost all z",
    Federer 4.3.2 (6), pp. 438-439, evaluated on one test form psi,
    for a Lipschitzian g; every point of g^-1{z} is a point of
    differentiability of g, and the sum is the numerical sum of
    2.1.1 over the whole fibre.  Supporting theorem. *)
Theorem slice_degree_lipschitz_value (T:C (k+n)) (hT:flat (k+n) T)
    (psi:DT k):
  measure_almost_everywhere Leb [set z|exists v:Y->\bar R,
    (forall y,g y=z->exists D:Hom Y Y,has_norm_differential NY NY Full g y D /\
      v y=(Num.sg (@euclidean_det R n (hom_as_linear D))*
        value k (sliceF T hT y) psi)%:E) /\
    numerical_sum [set y|g y=z] v=Some (value k (sliceG T hT z) psi)%:E].
Proof.
pose Q:=@map_slice_image R h2 N n k U hU f hLocal T hT psi.
have hQ:=map_slice_image_flat hLocal hT psi.
have[xi hXi]:=(@current_top_flat_density R h2 n Full hFull Q).1 hQ.
have[f1 [hV1 _]]:=@compact_summable_ambient_field_representative R h2 n n xi.
have hD1:@is_current_density_action R h2 n n Leb (fval f1) Q.
  rewrite hV1 hXi;exact:(@compact_summable_full_current_action R h2 n n xi).
pose c:=(-1)^+(n*k):R.
pose P1:=[set y|value k (sliceF T hT y) psi=c*pairing (raw xi y) Omega].
have hP1:Leb (~` P1)=0.
  have hAE:=measure_almost_everywhere_and hLeb
    (map_slice_exists_almost hLocal hT) (federer_4_3_1_slice_limit_formula hD1).
  apply:(measure_almost_everywhere_mono hLeb _ hAE)=>y [hS hL].
  rewrite /P1 /= -hV1;exact:(map_slice_radial_limit_unique (hS psi) hL).
have[w [hExt hAct]]:=@slice_degree_density_field R h2 n g hLip xi.
have hImg:@map_slice_image R h2 N n k U hU gf hgf T hT psi=
    @CurrentFlatLipschitzPushforward.value R h2 n n n Full Full hFull hFull
      g (fun _ _=>Logic.I) hgLocal
      (@compact_summable_multivector_current R h2 n n Full hFull xi)
      (@current_lipschitz_lebesgue_action_density_flat R h2 n n Full hFull xi).
  rewrite /map_slice_image.
  rewrite (@current_flat_lipschitz_pushforward_composition R h2 N n n n U Full
    Full hU hFull hFull f g (fun _ _=>Logic.I) (fun _ _=>Logic.I) hLocal hgLocal
    _ (map_slice_contraction_flat psi hT)).
  apply:(@current_flat_lipschitz_pushforward_congruence R h2 n n n Full Full
    hFull hFull g (fun _ _=>Logic.I) hgLocal).
  exact:hXi.
have hAct':@is_current_density_action R h2 n n Leb (fval w)
    (@map_slice_image R h2 N n k U hU gf hgf T hT psi).
  by rewrite hImg.
have hP2:=measure_almost_everywhere_and hLeb (map_slice_exists_almost hgf hT)
  (federer_4_3_1_slice_limit_formula hAct').
have hP3:=@slice_degree_density_fibre R h2 n g hLip xi (fval w) Omega hExt.
have hP4:measure_almost_everywhere Leb (~` (g @` (~` P1))).
  by rewrite /measure_almost_everywhere setCK;exact:slice_degree_null_image.
have hAll:=measure_almost_everywhere_and hLeb
  (measure_almost_everywhere_and hLeb hP2 hP3) hP4.
apply:(measure_almost_everywhere_mono hLeb _ hAll).
move=>z [[[hS hL] [v [hOn hSum]]] hGood].
exists (fun y=>(c%:E*v y)%E);split.
  move=>y hy;have[D [hD hv]]:=hOn y hy;exists D;split=>//.
  have hy1:P1 y by apply:contrapT=>hy1;apply:hGood;exists y.
  by rewrite hv hy1 -EFinM mulrCA.
rewrite numerical_sum_scale ?signr_eq0// hSum /=.
by rewrite (map_slice_radial_limit_unique (hS psi) hL) EFinM.
Qed.

End SliceDegreeLipschitz.
