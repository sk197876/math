(** Federer (1969), 4.3.20, p. 461. Intersecting with E^n
    restricted to a smooth form gives contraction by that
    form. Two such factors give the original wedge product. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormClassZeroTopology NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockCoordinates EuclideanBlockLinearMaps
  SmoothFunctionSpaceLaws SmoothTestSpaces CurrentSpaces CurrentDegreeTransport
  CurrentDegreeTransportComposition CurrentContraction CurrentSmoothLebesgue CurrentSmoothDuality
  SmoothCurrentFormProduct EuclideanFundamentalCurrent CurrentAmbientCartesianProduct
  CurrentEuclideanLinearSmooth CurrentProperSupport CurrentSplitMapProperSupport CurrentPushforwardMapAgreement
  CurrentLipschitzPushforwardSealed CurrentLipschitzPushforwardSmooth
  FlatCurrentsUP NormalCurrentsUP IntegralCurrentInclusions LocallyNormalScalarContraction MapSliceLocalFlat MapSliceSmoothLimit
  CurrentIntersectionMaps CurrentIntersectionDefinition CurrentIntersectionSmoothDensity
  CurrentIntersectionSmoothFibreMaps CurrentIntersectionSmoothPullback CurrentIntersectionSmoothFibreAction
  CurrentIntersectionSmoothFibreFlat CurrentIntersectionLocalProductFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothForm.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation U i := (@setT (X i)).
Local Notation hU i := (fun x : X i => fun _ : True =>
  @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i a := (@current_space R h2 i (U i) (hU i) a).
Local Notation E i a := (@current_smooth_space R h2 i (U i) (hU i) a).
Local Notation Loc i a := (@is_locally_flat_current R h2 i a (U i) (hU i)).
Local Notation Prod a b := (@current_ambient_cartesian_product R h2 n n a b).
Local Notation p := (@euclidean_first_block_map R n n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation hg := (@current_euclidean_linear_smooth R n M g (U n) (hU n)).
Local Notation hgLip := (@map_slice_smooth_local_lipschitz R n M (U n) g hg).
Local Notation gz := (@current_intersection_shifted_diagonal R n).
Local Notation hgz z := (@current_intersection_shifted_diagonal_smooth R n z).
Local Notation Tr i a d e := (@current_degree_transport R h2 i (U i) (hU i) a d e).
Local Notation Contract a d phi := (@current_contraction R h2 n a d (U n) (hU n) phi).
Local Notation Top := (@euclidean_fundamental_current R h2 n).
Local Notation Int k l d e S T hPair Z J :=
  (@is_current_intersection R h2 n k l d e S T hPair Z J).

(** Source for [current_intersection_smooth_form_factor]:
    the current E^n contracted with psi in Federer 4.3.20,
    p. 461, by the original contraction of 4.1.7, p. 355. *)
Definition current_intersection_smooth_form_factor l (hl : (l<=n)%N) (psi : E n (n-l)%N) : C n l :=
  Contract (n-l)%N l psi (Tr n n (n-l+l)%N (esym (subnK hl)) Top).
Local Notation Factor l hl psi := (@current_intersection_smooth_form_factor l hl psi).

(** Source for [federer_4_3_20_smooth_form]: S intersect
    (E^n contracted psi) equals S contracted psi, Federer
    4.3.20, p. 461. Local flatness suffices for the first
    factor by the pointwise proof of the displayed formula. *)
Theorem federer_4_3_20_smooth_form l d (hl : (l<=n)%N) (e : (n-l+d+l=d+n)%N)
    (S : C n (n-l+d)%N) (psi : E n (n-l)%N) :
  let k := (n-l+d)%N in
  let P := Tr M (k+l)%N (d+n)%N e (Prod k l S (Factor l hl psi)) in
  Loc n k S -> exists (hP : Loc M (d+n)%N P) (Z : C M d),
    Int k l d e S (Factor l hl psi) hP Z (Contract (n-l)%N d psi S).
Proof.
move=> k P hS.
pose eta := @current_smooth_duality_upper R h2 n l hl (U n) (hU n) psi.
have eFactor := @current_intersection_fundamental_density R h2 n l hl psi.
change (Factor l hl psi = @current_smooth_lebesgue_map R h2 n l eta) in eFactor.
rewrite /P eFactor.
have [hP hF] := @federer_4_3_20_smooth_fibres R h2 n l d hl e S eta hS.
pose s := (-1:R)^+((n+k) * l)%N.
pose phi := @current_smooth_duality_lower R h2 n l hl (U n) (hU n) eta.
pose Z := s*:@current_intersection_smooth_fibre R h2 n (n-l)%N d S phi 0.
have [hZ hZLoc] := hF 0.
exists hP, Z; split=> //; split=> //.
pose A := Contract (n-l)%N d psi S.
have hA := @current_intersection_locally_flat_contraction R h2 n (n-l)%N d psi S hS.
have hp : @is_current_proper_on_support R h2 n M d (U n) (hU n) (U M) A g (Range n).
  apply: (@current_split_map_proper_on_support R h2 n M d (U n) (U M) (hU n) A
    g p (Range n) (Range M))=> [x _| |].
  - exact: current_intersection_diagonal_section.
  - move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X M) (N n) (N M) (hN n) (hN M)
      (U n) g x (norm_class_continuous (hg 0%N)) Logic.I).
  - exact: (norm_class_continuous (@current_euclidean_linear_smooth R M n p (U M) (hU M) 0%N)).
exists hA, hp.
have ePhi : phi = psi := @current_smooth_duality_upper_lower_cancel R h2 n l hl (U n) (hU n) psi.
have eTran : @current_intersection_translated_form R h2 n (n-l)%N 0 psi = psi.
  apply: (smooth_function_extensional (@current_smooth_space_laws R h2 n (U n) (hU n) (n-l)%N))=> x _.
  by rewrite current_intersection_translated_form_values subr0.
have hs : s*s = 1 by rewrite -expr2 sqrr_sign.
change (@CurrentLipschitzPushforward.value R h2 n M d (U n) (U M) (hU n) (hU M)
  g (Range n) hgLip A hA hp = s*:Z).
rewrite /Z scalerA hs scale1r /current_intersection_smooth_fibre ePhi eTran -/A.
rewrite (@current_lipschitz_pushforward_smooth R h2 n M d (U n) (U M) (hU n) (hU M)
  g (Range n) hgLip hg A hA hp) /current_intersection_shifted_image.
apply: (@current_pushforward_map_agreement R h2 n M d (U n) (U M) (hU n) (hU M)
  g (gz 0) (Range n) (Range n) hg (hgz 0) A hp
  (@current_intersection_shifted_support_proper R h2 n 0 d A))=> x _.
by rewrite current_intersection_diagonalE /current_intersection_shifted_diagonal subr0.
Qed.

(** Source for [federer_4_3_20_smooth_wedge]: intersection of
    two original smooth form currents is the fundamental
    current contracted with their wedge product, Federer
    4.3.20, p. 461. *)
Theorem federer_4_3_20_smooth_wedge l d (hl : (l<=n)%N) (e : (n-l+d+l=d+n)%N)
    (hk : (n-l+d<=n)%N) (phi : E n (n-(n-l+d))%N) (psi : E n (n-l)%N) :
  let j := (n-l)%N in
  let k := (j+d)%N in
  let i := (n-k)%N in
  let eW := eq_trans (esym (addnA i j d)) (subnK hk) in
  let F := Factor k hk phi in
  let G := Factor l hl psi in
  let P := Tr M (k+l)%N (d+n)%N e (Prod k l F G) in
  exists (hP : Loc M (d+n)%N P) (Z : C M d),
    Int k l d e F G hP Z (Contract (i+j)%N d
      (@smooth_current_form_product R h2 n i j (U n) (hU n) phi psi)
      (Tr n n (i+j+d)%N (esym eW) Top)).
Proof.
move=> j k i eW F G P.
have hNor : @is_locally_normal_current R h2 n (U n) (hU n) k F.
  rewrite /F /current_intersection_smooth_form_factor current_intersection_fundamental_density.
  exact: current_intersection_smooth_factor_normal.
have hF : Loc n k F.
  move=> gamma.
  exact: (@normal_current_flat_finite_mass R h2 n k (U n) (hU n) _
    (@locally_normal_compact_scalar_contraction R h2 n (U n) (hU n) k gamma F hNor)).1.
have [hP [Z hJ]] := @federer_4_3_20_smooth_form l d hl e F psi hF.
exists hP, Z.
have eC := @current_intersection_smooth_contractions R h2 n i j d phi psi
  (Tr n n (i+j+d)%N (esym eW) Top).
rewrite current_degree_transport_composition in eC.
rewrite (Prop_irrelevance (eq_trans (esym eW) (esym (addnA i j d))) (esym (subnK hk))) in eC.
by rewrite -eC.
Qed.
End CurrentIntersectionSmoothForm.
