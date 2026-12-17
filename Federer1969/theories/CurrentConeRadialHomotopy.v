(** Federer (1969), 4.3.14, p. 454. The original affine homotopy
    of the identity and a positive dilation is cylinder-proper. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws NormRegularity NormBoundedLinearTopology NormClassZeroTopology
  NormRegularityOperations NormFiniteLinearBound FiniteNormMetricCompactness InnerNorm HilbertFormCompactness
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps
  CurrentSpaces CurrentWholeSupportClosed CurrentDilation CurrentOpenIdentitySmooth
  CurrentAffineHomotopySealed CurrentAffineHomotopyUP CurrentAffineHomotopyClass
  CurrentAffineHomotopyGeometry CurrentHomotopyUP CurrentHomotopyCylinder CurrentHomotopyCompactCylinder SliceTimeProducts
  CurrentProperSupport CurrentProperOnContainingSet CurrentCompactTimeCylinder
  CurrentContainingCompactCriterion ScalarCurrentIntervalCompact ProperMapUP
  CurrentAmbientCartesianProduct
  AdmissibleDeformationPushforward SmoothCompactSet CurrentHomotopyTimeVelocity
  CurrentMapDifferential CurrentAffineHomotopyDifferential CurrentDomainTransport
  CurrentDeformationChainSealed CurrentDeformationChainCongruence
  CurrentHomotopyGeometry CurrentHomotopySliceClass CurrentHomotopyEndpointProper
  CurrentHomotopyBoundaryCylinder CurrentHomotopyPositiveFormula
  CurrentPushforwardSealed CurrentPushforwardEqualDomain CurrentLipschitzPushforwardSmooth
  CurrentJoinSliceMapClass CurrentTranslationEndpointImages CurrentBoundary Bilinear.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentConeRadialHomotopy.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X p := (R_n R p).
Local Notation N p := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hN p := (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT p := (real_norm_metric_space (hN p)).
Local Notation U p := (@setT (X p)).
Local Notation hU p := (fun (x : X p) (_ : True) => norm_full_domain_interior (N p) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation A := (@setT R).
Local Notation m := (1+n)%N.
Local Notation F := (id : X n -> X n).
Local Notation G r := (@current_dilation_map R n r).
Local Notation H r := (@CurrentAffineHomotopy.value R n n F (G r)).
Local Notation p := (@euclidean_first_block_map R 1 n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation time z := (@euclidean_one_project R (p z)).
Local Notation factor r t := (1-t+t*r).

Definition current_cone_radial_homotopy_class r :
  @is_smooth_current_homotopy R n n A (U n) (U n) F (G r) (H r) :=
  @current_affine_ambient_homotopy R n n (U n) (hU n) F (G r)
    (@current_open_identity_smooth R n (U n) (hU n)) (@current_dilation_smooth R n r).

Local Notation hH r := (current_cone_radial_homotopy_class r).
Local Notation geo r := (hH r).1.
Local Notation hS r := (@current_homotopy_source_open R n n A (U n) (U n) F (G r) (H r) (geo r)).
Local Notation hV r := (@current_homotopy_target_open R n n A (U n) (U n) F (G r) (H r) (geo r)).

Definition current_cone_radial_homotopy_input r j (T : C j) :
    @current_space R h2 n (U n) (hS r) j :=
  @current_domain_transport R h2 n (U n) (hU n) (U n) (erefl _) (hS r) j T.

Local Notation Input r j := (@current_cone_radial_homotopy_input r j).
Local Notation Out r j := (@current_domain_transport R h2 n (U n) (hV r) (U n) (erefl _) (hU n) j).

(** Federer (1969), 4.3.14, p. 454, the two affine homotopy
    endpoint maps are [x] and [rx]. The path formula is
    [(1-t+tr)x]. Its derivatives are those of 4.1.9, p. 364. *)
Lemma current_cone_radial_homotopy_values r z :
  H r z = factor r (time z) *: (q z).
Proof.
by rewrite current_affine_homotopy_coordinates current_dilation_mapE /id scalerA -scalerDl.
Qed.

Lemma current_cone_radial_homotopy_velocity r t x :
  @current_homotopy_time_velocity R n n A (U n) (H r) t x = (r-1) *: x.
Proof.
have hAff a b : A a -> U n b -> @current_homotopy_slice_map R n n (H r) a b =
    (1-a) *: F b + a *: G r b.
  by move=> _ _; exact: (CurrentAffineHomotopy.laws F (G r) a b).
rewrite (@current_affine_homotopy_time_velocity R n n A (U n) (U n) F (G r) (H r)
  (current_cone_radial_homotopy_class r) hAff t x Logic.I Logic.I).
by rewrite current_dilation_mapE /id scalerBl scale1r.
Qed.

Lemma current_cone_radial_homotopy_space_differential r t x :
  @current_map_differential R n n (U n) (@current_homotopy_slice_map R n n (H r) t) x =
    @current_dilation_hom R n (factor r t).
Proof.
have e : @current_homotopy_slice_map R n n (H r) t = G (factor r t).
  apply: funext=> y.
  rewrite /current_homotopy_slice_map current_cone_radial_homotopy_values current_dilation_mapE.
  change ((1-euclidean_one_project (@euclidean_block_split R 1 n
    (euclidean_block_join (euclidean_one_embed t,y))).1 +
    euclidean_one_project (@euclidean_block_split R 1 n
    (euclidean_block_join (euclidean_one_embed t,y))).1*r) *:
    (@euclidean_block_split R 1 n (euclidean_block_join (euclidean_one_embed t,y))).2 =
    factor r t *:y).
  by rewrite euclidean_block_joinK euclidean_one_embedK.
by rewrite e current_dilation_differential.
Qed.

(** Federer (1969), 4.1.9, p. 363, the required closed cylinder
    properness. For [0<=t<=1] the radial factor is bounded below
    by [min(1,r)>0], so bounded image radius implies bounded source
    radius on the cylinder of 4.3.14, p. 454. Closed bounded sets
    are compact by 1.7.1, p. 28. *)
Lemma current_cone_radial_homotopy_proper r (hr : 0<r) j (T : C j) :
  @is_current_homotopy_proper R h2 n n j A (U n) (U n) F (G r) (H r)
    (geo r) (Input r j T).
Proof.
pose P := Input r j T.
pose support := @current_support R h2 n (U n) (hS r) j P.
pose W := @current_compact_time_cylinder_carrier R n support.
pose AU := @current_homotopy_product_domain R n A (U n).
pose actual := @current_map_on_containing_set R m n AU (U n) W
  (@current_homotopy_cylinder_in_domain R h2 n n j A (U n) (U n) F (G r) (H r) (geo r) P)
  (H r) (@current_homotopy_image R n n A (U n) (U n) F (G r) (H r) (geo r)).
pose global := @current_map_on_containing_set R m n (U m) (U n) W
  (fun _ _=>Logic.I) (H r) (fun _ _=>Logic.I).
have e : actual=global by apply: funext=> z; apply: val_inj.
change (is_proper_map actual); rewrite e /global.
apply: current_containing_compact_loci_proper=> K.
have hSplitP : continuous (fun z : XT m => (p z : XT 1)).
  apply: norm_bounded_linear_continuous.
  exact: (@norm_finite_linear_bounded R (X m) (X 1) (N m) (N 1) (hN m) (hN 1)
    m (@coordinate_basis R m) (@coordinate_basisP R m) p).
have hSplitQ : continuous (fun z : XT m => (q z : XT n)).
  apply: norm_bounded_linear_continuous.
  exact: (@norm_finite_linear_bounded R (X m) (X n) (N m) (N n) (hN m) (hN n)
    m (@coordinate_basis R m) (@coordinate_basisP R m) q).
have hBand : @closed (XT 1) [set t | 0 <= euclidean_one_project t <= 1].
  exact: compact_closed (@metric_hausdorff R (XT 1)) (@scalar_current_closed_interval_compact R 0 1).
have hW : @closed (XT m) W.
  apply: closedI.
  - exact: (@continuous_closedP (XT m) (XT 1) p).1 hSplitP _ hBand.
  exact: (@continuous_closedP (XT m) (XT n) q).1 hSplitQ _
    (@current_whole_support_closed R h2 n j (hS r) P).
have eAU : AU = U m.
  have eTime : @current_homotopy_time_domain R A = U 1 by [].
  by rewrite /AU /current_homotopy_product_domain eTime current_cartesian_full_domain.
have hSm := (hH r).2.
change (norm_class_all_orders (hN m) (hN n) AU (H r)) in hSm.
rewrite eAU in hSm.
have hCont : continuous (fun z : XT m => (H r z : XT n)).
  move=> z; exact: (@norm_class_zero_continuous_at R (X m) (X n) (N m) (N n) (hN m) (hN n)
    (U m) (H r) z (norm_class_continuous (hSm 0%N)) Logic.I).
have hK := compact_closed (@metric_hausdorff R (XT n)) (smooth_compact_is_compact K).
have hPre := (@continuous_closedP (XT m) (XT n) (H r)).1 hCont _ hK.
have [L hL] := @admissible_compact_norm_bound R n
  (smooth_compact_carrier K) (smooth_compact_is_compact K).
pose c := Num.min (1:R) r.
have hc : 0<c by rewrite /c lt_min ltr01 hr.
pose B := [set x : XT n | N n x <= L/c].
have hB := @finite_norm_metric_ball_compact R (X n) (N n) (hN n) n
  (@coordinate_basis R n) (@coordinate_basisP R n) (L/c).
apply: (@subclosed_compact (XT m) _ _ (closedI hW hPre)
  (@current_compact_time_cylinder_is_compact R n B hB))=> z [hz hKz].
split; first exact hz.1.
have hLow : c <= factor r (time z).
  have [ht0 ht1] := andP hz.1.
  have h1 : c <= 1 by rewrite /c ge_min lexx.
  have h2r : c <= r by rewrite /c ge_min lexx orbT.
  have ho : 0 <= 1 - time z by rewrite subr_ge0.
  have hA := ler_wpM2l ho h1.
  have hB' := ler_wpM2l ht0 h2r.
  have h := lerD hA hB'.
  by rewrite -mulrDl subrK mul1r mulr1 in h.
have hF := lt_le_trans hc hLow.
have hNq := inner_norm_nonnegative (@euclidean_inner_productP R n) (q z).
have hLim := hL _ hKz.
rewrite current_cone_radial_homotopy_values inner_normZ (gtr0_norm hF) in hLim.
change (N n (q z) <= L/c).
rewrite ler_pdivlMr // mulrC.
exact: (le_trans (ler_wpM2r hNq hLow) hLim).
Qed.

(** Federer (1969), 4.1.9, p. 363, for the affine homotopy
    in 4.3.14, p. 454. *)
Definition current_cone_radial_homotopy_chain r (hr : 0<r) j (T : C j) : C (1+j)%N :=
  Out r (1+j)%N (@CurrentDeformationChain.value R h2 n n j A (U n) (U n) F (G r) (H r)
    (hH r) (Input r j T) (@current_cone_radial_homotopy_proper r hr j T)).

Local Notation Chain r hr j := (@current_cone_radial_homotopy_chain r hr j).

Lemma current_cone_radial_homotopy_positive r (hr : 0<r) j (T : C j.+1) :
  @current_dilation R h2 n j.+1 r hr T - T =
    @current_boundary R h2 n j.+1 (U n) (hU n) (Chain r hr j.+1 T) +
    Chain r hr j (@current_boundary R h2 n j (U n) (hU n) T).
Proof.
pose P := Input r j.+1 T.
pose hProper := @current_cone_radial_homotopy_proper r hr j.+1 T.
pose B := @current_boundary R h2 n j (U n) (hU n) T.
pose PB := @current_boundary R h2 n j (U n) (hS r) P.
pose hPB := @current_homotopy_boundary_cylinder_proper R h2 n n j
  A (U n) (U n) F (G r) (H r) (geo r) P hProper.
pose hB := @current_cone_radial_homotopy_proper r hr j B.
have hInputB : PB = Input r j B.
  exact: esym (@current_domain_transport_boundary R h2 n (U n) (hU n) (U n) (erefl _) (hS r) j T).
have hChainB := @current_deformation_chain_current_congruence R h2 n n j
  A (U n) (U n) F (G r) (H r) (hH r) PB (Input r j B) hPB hB hInputB.
pose ends := @current_homotopy_endpoint_images R n n A (U n) (U n) F (G r) (H r) (geo r).
pose classes := @current_smooth_homotopy_endpoint_classes R n n A (U n) (U n) F (G r) (H r) (hH r).
pose pF := @current_homotopy_start_proper R h2 n n j.+1 A (U n) (U n) F (G r) (H r) (geo r) P hProper.
pose pG := @current_homotopy_end_proper R h2 n n j.+1 A (U n) (U n) F (G r) (H r) (geo r) P hProper.
pose Fp := @CurrentPushforward.value R h2 n n j.+1 (U n) (U n) (hS r) (hV r) P F ends.1 classes.1 pF.
pose Gp := @CurrentPushforward.value R h2 n n j.+1 (U n) (U n) (hS r) (hV r) P (G r) ends.2 classes.2 pG.
pose im x (_ : U n x) := (Logic.I : True).
have eF : Out r j.+1 Fp = T.
  rewrite (@current_pushforward_equal_domain R h2 n n j.+1 (U n) (U n) (hU n) (hS r) (hU n) (hV r)
    F im ends.1 (@current_join_slice_identity_smooth R n) classes.1 T
    (@current_whole_identity_support_proper R h2 n j.+1 T) pF).
  exact: current_support_proper_identity_pushforward.
have eG : Out r j.+1 Gp = @current_dilation R h2 n j.+1 r hr T.
  exact: (@current_pushforward_equal_domain R h2 n n j.+1 (U n) (U n) (hU n) (hS r) (hU n) (hV r)
    (G r) (@current_dilation_image R n r) ends.2 (@current_dilation_smooth R n r) classes.2 T
    (@current_dilation_proper R h2 n j.+1 r hr T) pG).
have h := @current_homotopy_positive_formula R h2 n n j A (U n) (U n) F (G r) (H r) (hH r) P hProper.
pose transport := Out r j.+1.
have e := congr1 transport h.
rewrite (Bilinear.linB (hom_linear transport)) (Bilinear.linD (hom_linear transport)) in e.
by rewrite /transport -/Gp -/Fp current_domain_transport_boundary hChainB eF eG in e.
Qed.
End CurrentConeRadialHomotopy.
