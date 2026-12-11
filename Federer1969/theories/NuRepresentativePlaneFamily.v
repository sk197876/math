(** Federer (1969), 4.2.26, p. 430. The mass equality for
    representatives supported on a finite union of affine m-planes.
    A closed plane cut and its complementary restriction retain the
    exact two ordinary variations. Equality on both parts makes their
    modulo-nu variations carried by the same disjoint sets. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AffineSubspaceSpace AffinePlaneCurrentRestriction IsotropyGroupTopology
  CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentSupportExtensionality
  CurrentMassSealed CurrentMassFiniteAlgebra CurrentIntegrationCriterion
  CurrentFiniteMassRepresentation
  NormalisedCurrentSealed CurrentOpenAmbientVariationSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  CurrentMeasurableRestriction CurrentOpenAmbientVariationLaws
  RectifiableCurrentBasic
  IntegralCurrentClassesUP IntegralCurrentNegate IntegralCurrentUnionInclusions
  FlatChainsModNuMass FlatChainsModNuMassApprox FlatChainsModNuSplit
  FlatChainsModNuVariationNegate
  FlatChainsModNuSlice MeasureUP MeasureBasic MeasureSplit MeasureRestriction
  MeasurePushforward RadonMeasureUP TopologicalBorel NormalTopCoefficient
  NuRepresentativeDefinition NuRepresentativeVariation
  NuRepresentativePlaneRestriction NuRepresentativePlaneProjection.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuRepresentativePlaneFamily.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation hU := (@normal_top_base_interior R n).
Local Notation UT := (current_domain R n setT).
Local Notation C := (@current_space R h2 n setT hU m).
Local Notation rep := (@is_integration_representable_current R h2 n m setT hU).
Local Notation rect := (@is_rectifiable_current R h2 n setT hU m).
Local Notation representative := (@nu_representative R h2 n setT hU nu m).
Local Notation spt := (@current_support R h2 n setT hU m).
Local Notation Mt := (@CurrentMass.value R h2 n m setT hU).
Local Notation Mnu := (@nu_mass R h2 n setT hU nu m).
Local Notation Vnu := (@nu_variation R h2 n setT hU nu m).
Local Notation image := (measure_pushforward (@set_val XT setT)).
Local Notation Gamma T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n m setT hU T hT).

(** Source for [nu_plane_ambient_measure_closed_split]: the closed
    splitting of a variation measure in Federer 4.2.26, pp. 428–430,
    written in the ambient space for the actual inclusion of U. *)
Lemma nu_plane_ambient_measure_closed_split (mu : set UT -> \bar R)
    (hr : is_radon_measure mu) (H : set XT) (hH : closed H) :
  image mu setT = (image mu H + image mu (~` H))%E.
Proof.
have hC : closed (@set_val XT setT @^-1` H : set UT).
  exact: (@continuous_closedP UT XT set_val).1
    (@set_type_val_continuous XT setT) H hH.
have hS := radon_open_measurable hr (closed_openC hC) setT.
rewrite setTI setTD setCK in hS.
by rewrite /measure_pushforward preimage_setT preimage_setC addeC.
Qed.

(** Source for [nu_plane_cut_mass_partition]: for the closed cut of
    Federer 4.2.26, p. 430, if both pieces minimize mass, their
    original variation measures are also their modulo-nu variations.
    The complementary carriers give the lower bound for M^nu(T)
    by the variation triangle inequality of p. 428. *)
Lemma nu_plane_cut_mass_partition (T : C) (hT : rep T)
    (H : set XT) (hH : closed H) (hRect : rect T) :
  let S := @nu_closed_restriction R h2 n m T hT H hH in
  Mnu S = Mt S -> Mnu (T - S) = Mt (T - S) -> Mnu T = Mt T.
Proof.
pose S := @nu_closed_restriction R h2 n m T hT H hH.
pose D := (T - S)%R.
change (Mnu S = Mt S -> Mnu D = Mt D -> Mnu T = Mt T).
move=> hMassS hMassD.
have hRS := @nu_closed_restriction_rectifiable R h2 n m T hT H hH hRect.
have hRD := @nu_flat_global_rect_sub R h2 n setT hU m T S hRect hRS.
have [KS hKS] := hRS.
have [KD hKD] := hRD.
have hFiniteS := rectifiable_current_finite_mass hKS.
have hFiniteD := rectifiable_current_finite_mass hKD.
have hS := @current_finite_mass_representation R h2 n m setT hU S hFiniteS.
have hD := @current_finite_mass_representation R h2 n m setT hU D hFiniteD.
have hVS := @federer_4_2_26_representative_ambient_variation_eq R h2 n
  setT hU nu m S hS hRS hMassS.
have hVD := @federer_4_2_26_representative_ambient_variation_eq R h2 n
  setT hU nu m D hD hRD hMassD.
rewrite (@nu_closed_restriction_variation R h2 n m T hT H hH hS) in hVS.
rewrite (@nu_closed_restriction_remainder_variation R h2 n m T hT H hH hD)
  in hVD.
have hm := @current_open_ambient_variation_measure R h2 n m setT hU T hT.
have hSub0 : (~` H `&` H) = set0.
  apply/seteqP; by split=> [x [hN hY]|x []].
have hNullS : image (Vnu S) (~` H) = 0%E.
  by rewrite hVS /measure_restrict setICr (measure_empty hm).
have hNullD : image (Vnu D) H = 0%E.
  by rewrite hVD /measure_restrict hSub0 (measure_empty hm).
have [K hK] := hRect.
have hUpper := @nu_mass_le_rect_mass R h2 n setT hU nu K m T hK.
have hFT := le_lt_trans hUpper (rectifiable_current_finite_mass hK).
have hFS : (Mnu S < +oo)%E.
  by rewrite hMassS.
have hFD : (Mnu D < +oo)%E.
  by rewrite hMassD.
have hIFT := rectifiable_current_is_integral_flat hRect.
have hIFS := rectifiable_current_is_integral_flat hRS.
have hIFD := rectifiable_current_is_integral_flat hRD.
have hIFNS : @is_integral_flat_current R h2 n setT hU m (- S).
  have [KS' hKS'] := hIFS; exists KS'.
  exact: integral_flat_current_negate_supported.
have hIFND : @is_integral_flat_current R h2 n setT hU m (- D).
  have [KD' hKD'] := hIFD; exists KD'.
  exact: integral_flat_current_negate_supported.
have hFNS : (Mnu (-S) < +oo)%E by rewrite nu_mass_negate.
have hFND : (Mnu (-D) < +oo)%E by rewrite nu_mass_negate.
have hNS := @nu_variation_negate R h2 n setT hU nu m S hIFS hFS.
have hND := @nu_variation_negate R h2 n setT hU nu m D hIFD hFD.
have hSVal : image (Vnu S) H = Gamma T hT H.
  by rewrite hVS /measure_restrict setIid.
have hDVal : image (Vnu D) (~` H) = Gamma T hT (~` H).
  by rewrite hVD /measure_restrict setIid.
have hSV : (Gamma T hT H <= image (Vnu T) H)%E.
  have hSum : (T + (- D))%R = S by rewrite /D opprB addrC subrK.
  have hTri := @nu_variation_subadditive R h2 n setT hU nu m
    T (-D) hIFT hIFND hFT hFND (@set_val XT setT @^-1` H).
  rewrite hSum hND in hTri.
  change (is_true (image (Vnu S) H <=
    image (Vnu T) H + image (Vnu D) H)%E) in hTri.
  by rewrite hSVal hNullD adde0 in hTri.
have hDV : (Gamma T hT (~` H) <= image (Vnu T) (~` H))%E.
  have hTri := @nu_variation_subadditive R h2 n setT hU nu m
    T (-S) hIFT hIFNS hFT hFNS (@set_val XT setT @^-1` (~` H)).
  rewrite hNS in hTri.
  change (is_true (image (Vnu D) (~` H) <=
    image (Vnu T) (~` H) + image (Vnu S) (~` H))%E) in hTri.
  by rewrite hDVal hNullS adde0 in hTri.
have [_ [hRadV eV]] := @nu_variation_total R h2 n setT hU nu m T hIFT hFT.
have hRadM := distribution_representation_radon
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 n m setT hU T hT)).
apply/eqP; rewrite eq_le hUpper /=.
have eOrdParts := nu_plane_ambient_measure_closed_split hRadM hH.
rewrite -(@current_open_ambient_variation_actual R h2 n m setT hU T hT)
  in eOrdParts.
rewrite -(@current_open_ambient_variation_total R h2 n m setT hU T hT)
  eOrdParts.
have eTotal : image (Vnu T) setT = Mnu T.
  by rewrite /measure_pushforward preimage_setT.
rewrite -eTotal (nu_plane_ambient_measure_closed_split hRadV hH).
exact: (leeD hSV hDV).
Qed.

(** Source for [nu_affine_family_union]: the finite carrier appearing
    in the second case of Federer 4.2.26, p. 430. *)
Definition nu_affine_family_union (D : seq (set X)) : set X :=
  [set x | exists A, List.In A D /\ A x].

(** Source for [nu_affine_family_union_cons]: the induction split
    at the first plane for Federer 4.2.26, p. 430. *)
Lemma nu_affine_family_union_cons (A : set X) (D : seq (set X)) :
  nu_affine_family_union (A :: D) = A `|` nu_affine_family_union D.
Proof.
apply/seteqP; split.
- move=> x [B [[<-|hB] hx]]; first by left.
  right; by exists B.
move=> x [hx|[B [hB hx]]].
- exists A; split=> //; by left.
exists B; split=> //; by right.
Qed.

(** Source for [nu_affine_family_union_closed]: a finite family of
    closed planes gives a closed carrier in Federer 4.2.26, p. 430. *)
Lemma nu_affine_family_union_closed (D : seq (set X)) :
  (forall A, List.In A D -> @is_affine_subspace_dim R X m A) ->
  @closed XT (nu_affine_family_union D).
Proof.
elim: D=> [|A D ih] hPlane.
- have -> : nu_affine_family_union [::] = set0.
    apply/seteqP; by split=> [x [B [[] _]]|x []].
  exact: closed0.
rewrite nu_affine_family_union_cons.
apply: closedU.
- apply: (@affine_plane_own_norm_closed R n m A).
  apply: hPlane; by left.
apply: ih=> B hB; apply: hPlane; by right.
Qed.

(** Source for [federer_4_2_26_representative_affine_family_mass]:
    the second case of Federer 4.2.26, p. 430. The actual representative
    carried by finitely many affine m-planes has M^nu(T)=M(T).
    Repeated planes, empty cuts and dimension zero are included. *)
Theorem federer_4_2_26_representative_affine_family_mass (T : C)
    (D : seq (set X)) :
  (0 < nu)%N -> representative T ->
  (forall A, List.In A D -> @is_affine_subspace_dim R X m A) ->
  spt T `<=` nu_affine_family_union D -> Mnu T = Mt T.
Proof.
move=> hNu; elim: D T => [|A D ih] T hRep hPlanes hSupport.
- have hZero : T = 0.
    apply: (@current_empty_support_iff_zero R h2 n m setT hU T).1.
    move=> x hx; by have [B [[] _]] := hSupport x hx.
  have [K hK] := hRep.1.
  have hUpper := @nu_mass_le_rect_mass R h2 n setT hU nu K m T hK.
  have hLower := @nu_mass_ge0 R h2 n setT hU nu m T.
  have hMass0 : Mt T = 0%E by rewrite hZero current_mass_zero.
  apply/eqP; rewrite eq_le hUpper /=.
  by rewrite hMass0.
have hA : @is_affine_subspace_dim R X m A by apply: hPlanes; left.
have hD B : List.In B D -> @is_affine_subspace_dim R X m B.
  by move=> hB; apply: hPlanes; right.
have hDA := nu_affine_family_union_closed hD.
have hCA := @affine_plane_own_norm_closed R n m A hA.
have [hT _] := hRep.2.
pose S := @nu_closed_restriction R h2 n m T hT A hCA.
pose P := (T - S)%R.
have [hS hP] := @nu_closed_restriction_representative R h2 n m T hT A
  hCA nu hRep.
have hSS := @nu_closed_restriction_support R h2 n m T hT A hCA.
have hSP := @nu_closed_restriction_remainder_support R h2 n m T hT A hCA
  (nu_affine_family_union D) hDA.
have hMassP : Mnu P = Mt P.
  apply: (ih P hP hD).
  apply: hSP.
  by rewrite -nu_affine_family_union_cons.
apply: (@nu_plane_cut_mass_partition T hT A hCA hRep.1); last exact: hMassP.
exact: (@federer_4_2_26_representative_affine_plane_mass R h2 n m nu
  S A hNu hS hA hSS).
Qed.
End NuRepresentativePlaneFamily.
