(** Federer (1969), 4.3.1, p. 437, top: "If f_j : U -> R^n are maps of
    class infinity such that
      sup {|f_j(x) - f(x)| : x in K} -> 0 as j -> infinity,
      sup {||Df_j(x)|| : x in K and j = 1, 2, 3, ...} < infinity,
    then F_K(T restricted f_j^# phi - T restricted f^# phi) -> 0 as
    j -> infinity", for T in F_(m,K)(U), f locally Lipschitzian and
    phi a bounded Baire n-form, concluded "from these estimates" of
    p. 436.  We write n = j + 1 and m = k + n.  The proof chooses P in
    N_(m,K)(U) with F_K(T - P) small (4.1.12, p. 367) and splits
      T restricted f_i^# phi - T restricted f^# phi
    into the f_i-part and the f-part of T - P and the difference of the
    P-parts.  The f-part of T - P is bounded by Lip(f|K)^n F_K(T - P)
    M(phi) (p. 436).  Since Lip(f_i|K) need not be bounded in i, the
    f_i-part uses the smooth estimate of MapSliceSmoothFlat.v with
    sup_K ||Df_i||.  The P-part is the homotopy estimate of p. 436 with
    sigma_i = Lip(F) + ||Df_i||, where F is a globally Lipschitzian map
    equal to f near K (4.1.14, p. 371); the currents T restricted f^#
    phi depend only on f near spt T, and ||DF|| <= Lip(F) almost
    everywhere by Rademacher's theorem 3.1.6, p. 216. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom ModuleQuotient RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormDifferentialLipschitzBound
  NormOpenDomainLaws NormRegularity NormClassOneUP
  NormLocalLipschitzScalarProduct NormClassZeroArithmetic
  NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanHomOperator HomSpaceTopology EuclideanLebesgueDimensions
  MeasureAlmostUP MeasureAlmostBasic Rademacher LipschitzUP SmoothCompactSet
  SmoothTestSpaces CurrentDomain CurrentSpaces CurrentEvaluation
  CurrentCoefficientNorms
  CurrentContraction CurrentContractionSupport CurrentMassUP
  CurrentMassSealed CurrentMassBasic CurrentMassDegreeTransport
  CurrentDegreeTransport CurrentBoundary NormalCurrentsUP
  NormalCurrentDegreeTransport NormalCurrentFiniteMass FlatCurrentsUP
  FlatCurrentClosure FlatCurrentFinite CurrentFlatNorm
  CurrentFlatFiniteArithmetic
  CurrentSliceFlatLength ExtendedRealOrderTopology CurrentMapDifferential
  CurrentMapDifferentialNormContinuity CurrentCompactMajorantApproximationUP
  CurrentCompactSmoothApproximation CurrentLipschitzCompactPlateau
  EuclideanLocalLipschitzCompactSupport CurrentApproximationOpenRestriction
  CurrentFlatSupportNeighbourhoodRestriction
  CurrentFlatLipschitzSourceNeighbourhood
  CurrentLipschitzPushforwardExtensional CurrentFlatLipschitzPushforwardSealed
  AlternatingForms MapSliceTopAction MapSliceImage MapSliceCurrent
  MapSliceContinuity MapSliceHomotopyFlat MapSliceSmoothFlat.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [map_slice_limit_arithmetic]: the choice of delta and
    of the index in "from these estimates we conclude", Federer 4.3.1,
    p. 437: a1 d + (e kh + a2 d) < eps when d < eps / (2 (a1 + a2 + 1))
    and e = eps / (2 (kh + 1)).  Supporting lemma. *)
Lemma map_slice_limit_arithmetic (R:realType) (a1 a2 kh d e eps:R):
  0<=a1->0<=a2->0<=kh->0<=d->0<eps->d<eps/(2*(a1+a2+1))->
  e=eps/(2*(kh+1))->a1*d+(e*kh+a2*d)<eps.
Proof.
move=>h1 h2 hk hd hEps hD he.
have ha:0<2*(a1+a2+1) by apply:mulr_gt0;lra.
have hk1:kh+1!=0 by rewrite gt_eqF//;lra.
have hE:e*(kh+1)=eps/2 by rewrite he invfM mulrA mulfVK.
have he0:0<=e by rewrite he;apply:divr_ge0;lra.
move:hD;rewrite ltr_pdivlMr// =>hD.
nra.
Qed.

(** Source for [map_slice_smooth_local_lipschitz]: a map of class
    infinity on U is locally Lipschitzian, so the maps f_j of Federer
    4.3.1, p. 437, are admissible in the definition of p. 435 (3.1.1,
    p. 209).  Supporting lemma. *)
Lemma map_slice_smooth_local_lipschitz (R:realType) N n (U:set (R_n R N))
    (g:R_n R N->R_n R n):
  norm_class_all_orders (inner_norm_real_norm (@euclidean_inner_productP R N))
    (inner_norm_real_norm (@euclidean_inner_productP R n)) U g->
  @is_locally_metric_lipschitz R
    (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R N)))
    (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) U g.
Proof.
move=>hg;apply:norm_class_one_locally_metric_lipschitz.
apply/(norm_class_firstP
  (inner_norm_real_norm (@euclidean_inner_productP R N))
  (inner_norm_real_norm (@euclidean_inner_productP R n)));exact:hg 1%N.
Qed.

Section MapSliceSmoothLimit.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N j k:nat.
Local Notation n:=j.+1.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation hImage:=(fun (x:X) (_:U x)=>I).
Local Notation A:=(A_m Y R^o n).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation C d:=(@current_space R h2 N U hU d).
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation M d:=(@CurrentMass.value R h2 N d U hU).
Local Notation bd d:=(@current_boundary R h2 N d U hU).
Local Notation Tr a b e:=(@current_degree_transport R h2 N U hU a b e).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d K:=(@current_flat_norm R h2 N d U hU K).
Local Notation spt d:=(@current_support R h2 N U hU d).
Local Notation hE d:=(@current_smooth_space_laws R h2 N U hU d).
Local Notation inc d:=(smooth_test_inclusion (hE d)).
Local Notation contract psi T:=
  (@current_contraction R h2 N k n U hU (inc k psi) T).
Local Notation Op:=(@euclidean_operator_norm R N n).
Local Notation Dm g x:=(@current_map_differential R N n U g x).
Local Notation S g hg T hT phi:=
  (@map_slice_form_contraction R h2 N n k U hU g hg T hT phi).

(** Source for [map_slice_lipschitz_ae_majorant]: if Lip(F) <= L and
    L <= sigma on U, then ||DF(x)|| <= sigma(x) for L^N almost all x in
    U, by Rademacher's theorem, Federer 3.1.6, p. 216; this gives sigma
    "as in 4.1.14", p. 371, used in 4.3.1, pp. 436-437.  Supporting
    lemma. *)
Lemma map_slice_lipschitz_ae_majorant (F:X->Y) (L:R) (sigma:X->R^o):
  0<=L->(forall x y,NY (F x-F y)<=L*NX (x-y))->(forall x,U x->L<=sigma x)->
  @is_current_ae_differential_majorant R N n U F sigma.
Proof.
move=>hL hLip hSigma.
have hPositive:0<L+1 by lra.
have hMetric:@is_metric_lipschitz R
    (inner_metric_space (@euclidean_inner_productP R N))
    (inner_metric_space (@euclidean_inner_productP R n)) setT F.
  exists (L+1);split=>//;split;[exact:ltW hPositive|move=>x y _ _].
  apply:le_trans (hLip x y) _.
  apply:ler_wpM2r;first exact:(real_seminorm_nonnegative hNX.1 (x-y)).
  by rewrite lerDl.
apply:(measure_almost_everywhere_mono (euclidean_lebesgue_is_measure R N) _
  (federer_3_1_6 hMetric))=>x [D hD] hx.
exists D;split.
  exact:(@norm_differential_restrict R X Y NX NY setT U F x D
    (fun _ _=>I) (hU x hx) hD).
apply:le_trans (hSigma x hx).
apply:hom_operator_norm_least=>// v.
exact:(@norm_differential_global_lipschitz_bound R X Y NX NY hNX hNY F x D L
  hD hLip v).
Qed.

(** Source for [map_slice_smooth_ae_majorant]: for g of class infinity
    and ||Dg(x)|| <= sigma(x) for x in U, sigma majorises ||Dg|| almost
    everywhere as in Federer 4.1.14, p. 371; used for the maps f_j of
    4.3.1, p. 437.  Supporting lemma. *)
Lemma map_slice_smooth_ae_majorant (g:X->Y) (sigma:X->R^o):
  norm_class_all_orders hNX hNY U g->(forall x,U x->Op (Dm g x)<=sigma x)->
  @is_current_ae_differential_majorant R N n U g sigma.
Proof.
move=>hg hSigma.
have hm:=euclidean_lebesgue_is_measure R N.
apply:(measure_almost_everywhere_mono hm _
  (measure_almost_everywhere_true hm))=>x _ hx.
exists (Dm g x);split;last exact:hSigma x hx.
exact:(current_map_differential_actual hg hx).
Qed.

(** Source for [map_slice_image_locality]: f#(T restricted psi) depends
    only on f near spt T, Federer 4.1.14, p. 371, for the images used in
    4.3.1, p. 435.  Supporting lemma: maps agreeing on an open W
    containing spt T have the same images. *)
Lemma map_slice_image_locality (W:set X)
    (hW:forall x,W x->norm_domain_interior NX W x) (hWU:forall x,W x->U x)
    (f F:X->Y) (hF:@is_locally_metric_lipschitz R XT YT U f)
    (hG:@is_locally_metric_lipschitz R XT YT U F)
    (hAgree:forall x,W x->f x=F x) (T:C (k+n)) (hT:flat (k+n) T)
    (hSpt:spt (k+n) T `<=` W) (psi:DT k):
  @map_slice_image R h2 N n k U hU f hF T hT psi=
  @map_slice_image R h2 N n k U hU F hG T hT psi.
Proof.
have hSptC:spt n (contract psi T) `<=` W.
  move=>x hx;apply:hSpt.
  exact:(@current_contraction_support_subset R h2 N k n U hU (inc k psi) T
    x hx).
have[hS _]:=@flat_current_support_neighbourhood_restriction R h2 N n U W
  hU hW hWU (contract psi T) (map_slice_contraction_flat psi hT) hSptC.
rewrite /map_slice_image.
rewrite (@current_flat_lipschitz_pushforward_open_restriction R h2 N n n U W
  Full hU hW hFull hWU f hImage hF (contract psi T) _ hSptC hS).
rewrite (@current_flat_lipschitz_pushforward_open_restriction R h2 N n n U W
  Full hU hW hFull hWU F hImage hG (contract psi T) _ hSptC hS).
exact:(@current_flat_lipschitz_pushforward_domain_agreement R h2 N n n W
  Full hW hFull f F _ _ _ _ hAgree _ hS).
Qed.

(** Source for [map_slice_form_contraction_locality]: T restricted
    f^# phi depends only on f near spt T, Federer 4.3.1, p. 435, through
    4.1.14, p. 371.  Supporting lemma for the replacement of f by a
    globally Lipschitzian map near K at the top of p. 437. *)
Lemma map_slice_form_contraction_locality (W:set X)
    (hW:forall x,W x->norm_domain_interior NX W x) (hWU:forall x,W x->U x)
    (f F:X->Y) (hF:@is_locally_metric_lipschitz R XT YT U f)
    (hG:@is_locally_metric_lipschitz R XT YT U F)
    (hAgree:forall x,W x->f x=F x) (T:C (k+n)) (hT:flat (k+n) T)
    (hSpt:spt (k+n) T `<=` W) (phi:Y->A):
  is_map_slice_bounded_baire_form h2 phi->S f hF T hT phi=S F hG T hT phi.
Proof.
move=>hPhi;apply:(@current_values_extensional R h2 N k U hU)=>psi.
rewrite (@map_slice_form_contraction_value R h2 N n k U hU f hF T hT phi
  hPhi psi).
rewrite (@map_slice_form_contraction_value R h2 N n k U hU F hG T hT phi
  hPhi psi).
by rewrite /map_slice_functional (map_slice_image_locality hW hWU hF hG
  hAgree hT hSpt psi).
Qed.

Variable f:X->Y.
Hypothesis hFLocal:@is_locally_metric_lipschitz R XT YT U f.

(** Source for [federer_4_3_1_smooth_limit]: "If f_j : U -> R^n are
    maps of class infinity such that sup {|f_j(x) - f(x)| : x in K} -> 0
    as j -> infinity, sup {||Df_j(x)|| : x in K and j = 1, 2, 3, ...} <
    infinity, then F_K(T restricted f_j^# phi - T restricted f^# phi)
    -> 0 as j -> infinity", Federer 4.3.1, p. 437.  Direct formalisation
    (epsilon form) for T in F_(m,K)(U), phi a bounded Baire n-form and
    n >= 1; the map f_j enters through its own Lipschitz witness
    [map_slice_smooth_local_lipschitz]. *)
Theorem federer_4_3_1_smooth_limit (K:smooth_compact_set hNX U)
    (T:C (k+n)) (hTK:FlatK (k+n) K T) (hT:flat (k+n) T) (phi:Y->A)
    (fs:nat->X->Y) (hFs:forall i,norm_class_all_orders hNX hNY U (fs i)):
  is_map_slice_bounded_baire_form h2 phi->
  (forall e:R,0<e->exists I:nat,forall i,(I<=i)%N->
    forall x,smooth_compact_carrier K x->NY (fs i x-f x)<=e)->
  (exists Cd:R,forall i x,smooth_compact_carrier K x->Op (Dm (fs i) x)<=Cd)->
  forall eps:R,0<eps->exists I:nat,forall i,(I<=i)%N->
    (FK k K (S (fs i) (map_slice_smooth_local_lipschitz (hFs i)) T hT phi-
      S f hFLocal T hT phi)<eps%:E)%E.
Proof.
move=>hPhi hConv [Cd hCd] eps hEps.
have[B [hB0 hB]]:=hPhi.2.
have[L [Z [g [hLeast _]]]]:=
  @current_lipschitz_compact_smooth_approximation_exists R N n U Full hU
    hFull K f hFLocal hImage.
have hL0:0<=L:=(least_metric_lipschitz_bound hLeast).1.
pose C0:=`|Cd|.
have hC00:0<=C0 by exact:normr_ge0.
have hC0 i x:smooth_compact_carrier K x->Op (Dm (fs i) x)<=C0.
  by move=>hx;apply:le_trans (hCd i x hx) (ler_norm Cd).
have[F [W [Cc [hWo [hKW [hWU [hFW [hCc [_ [hOff hFG]]]]]]]]]]:=
  @current_lipschitz_compact_plateau_exists R X Y NX NY hNX hNY N
    (@coordinate_basis R N) (@coordinate_basisP R N) U hU K f hFLocal.
have[LF [hLF hFLip]]:=@euclidean_local_lipschitz_compact_support_global R N
  Y NY hNY F Cc hCc hOff hFG.
have hFU:@is_locally_metric_lipschitz R XT YT U F:=
  @metric_local_lipschitz_domain_restriction R XT YT setT U F
    (fun _ _=>I) hFG.
have hWI:forall x,W x->norm_domain_interior NX W x.
  move=>x hx.
  exact:(@norm_domain_interior_neighbourhood R X NX hNX W x).2
    (open_nbhs_nbhs (conj hWo hx)).
pose sigma i:=fun x:X=>(LF+Op (Dm (fs i) x):R^o).
have hSigma i:norm_class_zero NX (fun t:R^o=>`|t|) U (sigma i).
  apply:(norm_class_zero_add (@scalar_absolute_value_norm R)).
    exact:(norm_class_zero_constant (@scalar_absolute_value_norm R) _ hU).
  exact:(current_class_one_differential_norm_continuous (hFs i 1%N)).
have hFMaj i:@is_current_ae_differential_majorant R N n U F (sigma i).
  apply:(map_slice_lipschitz_ae_majorant (ltW hLF) hFLip)=>x _.
  by rewrite /sigma lerDl;exact:hom_operator_norm_nonnegative.
have hGMaj i:@is_current_ae_differential_majorant R N n U (fs i) (sigma i).
  apply:(map_slice_smooth_ae_majorant (hFs i))=>x _.
  by rewrite /sigma lerDr;exact:ltW hLF.
pose c0:=LF+C0.
have hSigmaK i x:smooth_compact_carrier K x->sigma i x<=c0.
  by move=>hx;rewrite /sigma /c0 lerD2l;exact:hC0 i x hx.
pose a1:=2^+(k+n).+1*C0^+n*B.
pose a2:=L^+n*B.
have ha1:0<=a1 by rewrite /a1;apply:mulr_ge0=>//;apply:mulr_ge0;
  exact:exprn_ge0.
have ha2:0<=a2 by rewrite /a2;apply:mulr_ge0=>//;exact:exprn_ge0.
pose delta:=eps/(2*(a1+a2+1)).
have hDelta:0<delta by rewrite /delta;apply:divr_gt0=>//;
  apply:mulr_gt0;lra.
have[P [hPN hPF]]:=hTK delta hDelta.
have hPK:FlatK (k+n) K P:=map_slice_normal_flat hPN.
have hPflat:flat (k+n) P:=ex_intro _ K hPK.
have hDK:FlatK (k+n) K (T-P).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) T P hTK hPK).
have[d [hd0 hd]]:=map_slice_flat_norm_value hDK.
have hdD:d<delta by rewrite -lte_fin -hd.
have hTrN:=(@normal_current_degree_transport R h2 N U hU _ _ (addnS k j)
  P).1 hPN.1.
have hNM:=normal_current_finite_normal_mass hTrN.
have hM0:=@current_mass_nonnegative R h2 N (k+j).+1 U hU
  (Tr _ _ (addnS k j) P).
have hdM0:=@current_mass_nonnegative R h2 N (k+j) U hU
  (bd (k+j) (Tr _ _ (addnS k j) P)).
have hPfin:(M (k+n) P< +oo)%E.
  rewrite -(@current_mass_degree_transport R h2 N U hU _ _ (addnS k j) P).
  by apply:le_lt_trans hNM;exact:leeDl hdM0.
have hdPfin:(M (k+j) (bd (k+j) (Tr _ _ (addnS k j) P))< +oo)%E.
  by apply:le_lt_trans hNM;exact:leeDr hM0.
have[mP [hmP0 hmP]]:=@current_finite_mass_value R h2 N (k+n) U hU _ hPfin.
have[mdP [hmdP0 hmdP]]:=@current_finite_mass_value R h2 N (k+j) U hU _
  hdPfin.
pose kh:=2^+(k+n)*B*(c0^+j*(mP+mdP)).
have hc0:0<=c0 by rewrite /c0;apply:addr_ge0=>//;exact:ltW hLF.
have hkh:0<=kh.
  rewrite /kh;apply:mulr_ge0;first by apply:mulr_ge0=>//;exact:exprn_ge0.
  by apply:mulr_ge0;[exact:exprn_ge0|exact:addr_ge0].
pose e:=eps/(2*(kh+1)).
have he:0<e by rewrite /e;apply:divr_gt0=>//;apply:mulr_gt0;lra.
have[I hI]:=hConv e he.
exists I=>i hi.
pose hgi:=map_slice_smooth_local_lipschitz (hFs i).
have hLoc:S f hFLocal P hPflat phi=S F hFU P hPflat phi.
  apply:(map_slice_form_contraction_locality hWI hWU hFLocal hFU _ hPflat
    _ hPhi).
  - by move=>x hx;rewrite hFW.
  - move=>x hx;apply:hKW.
    exact:(@flat_current_supported_support R h2 N (k+n) U hU K P hPK x hx).
have h1:=@map_slice_smooth_flat_difference R h2 N n k U hU (fs i) hgi
  (hFs i) K C0 hC00 (hC0 i) T P hTK hPK hT hPflat phi B d hPhi hB hd.
have he' x:smooth_compact_carrier K x->NY (fs i x-F x)<=e.
  by move=>hx;rewrite hFW;[exact:hI i hi x hx|exact:hKW].
have h2':=map_slice_homotopy_flat_sup_bound hFU hgi (hSigma i) (hFMaj i)
  (hGMaj i) hPflat hPN hPhi hB he' (hSigmaK i) hmP hmdP.
have hPT:FK (k+n) K (P-T)=d%:E.
  rewrite -opprB current_flat_finite_negate// hd;exact:ltry.
have hPTK:FlatK (k+n) K (P-T).
  exact:(@subspace_sub R (C (k+n)) (@flat_current_subspace R h2 N (k+n) U hU
    K) P T hPK hTK).
have h3:=map_slice_form_contraction_flat_difference hFLocal hLeast hPK hTK
  hPflat hT hPhi hB hPT.
have hSplit:S (fs i) hgi T hT phi-S f hFLocal T hT phi=
    (S (fs i) hgi T hT phi-S (fs i) hgi P hPflat phi)+
    ((S (fs i) hgi P hPflat phi-S F hFU P hPflat phi)+
     (S f hFLocal P hPflat phi-S f hFLocal T hT phi)).
  by rewrite -hLoc !subrKA.
rewrite hSplit.
apply:le_lt_trans (current_flat_norm_triangle _ _ _) _.
apply:le_lt_trans (leeD (lexx _) (current_flat_norm_triangle _ _ _)) _.
apply:le_lt_trans (leeD h1 (leeD h2' h3)) _.
rewrite -!EFinD lte_fin.
have->:2^+(k+n)*B*(e*c0^+j*(mP+mdP))=e*kh by rewrite /kh;ring.
have->:L^+n*d*B=a2*d by rewrite /a2;ring.
exact:(map_slice_limit_arithmetic ha1 ha2 hkh hd0 hEps hdD (erefl e)).
Qed.
End MapSliceSmoothLimit.

Section MapSliceSmoothLimitZero.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R 0).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R 0)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R 0)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Local Notation A:=(A_m Y R^o 0).
Local Notation flat d:=(@is_flat_current R h2 N d U hU).
Local Notation FlatK d K:=(@is_flat_current_supported_in R h2 N d U hU K).
Local Notation FK d K:=(@current_flat_norm R h2 N d U hU K).
Local Notation Op:=(@euclidean_operator_norm R N 0).
Local Notation Dm g x:=(@current_map_differential R N 0 U g x).
Local Notation S g hg T hT phi:=
  (@map_slice_form_contraction R h2 N 0 k U hU g hg T hT phi).
Variable f:X->Y.
Hypothesis hFLocal:@is_locally_metric_lipschitz R XT YT U f.

(** Source for [federer_4_3_1_smooth_limit_zero]: the assertion of
    Federer 4.3.1, p. 437, top, in the degenerate case n = 0: every map
    into R^0 equals f, so the differences vanish.  Direct formalisation
    (epsilon form) with the hypotheses of [federer_4_3_1_smooth_limit]. *)
Theorem federer_4_3_1_smooth_limit_zero (K:smooth_compact_set hNX U)
    (T:@current_space R h2 N U hU (k+0)) (hTK:FlatK (k+0) K T)
    (hT:flat (k+0) T) (phi:Y->A)
    (fs:nat->X->Y) (hFs:forall i,norm_class_all_orders hNX hNY U (fs i)):
  is_map_slice_bounded_baire_form h2 phi->
  (forall e:R,0<e->exists I:nat,forall i,(I<=i)%N->
    forall x,smooth_compact_carrier K x->NY (fs i x-f x)<=e)->
  (exists Cd:R,forall i x,smooth_compact_carrier K x->Op (Dm (fs i) x)<=Cd)->
  forall eps:R,0<eps->exists I:nat,forall i,(I<=i)%N->
    (FK k K (S (fs i) (map_slice_smooth_local_lipschitz (hFs i)) T hT phi-
      S f hFLocal T hT phi)<eps%:E)%E.
Proof.
move=>_ _ _ eps hEps;exists 0%N=>i _.
have hfi:fs i=f.
  apply:funext=>x;apply/ffunP=>-[m hm].
  by exfalso;rewrite ltn0 in hm.
move:(map_slice_smooth_local_lipschitz (hFs i));rewrite hfi=>w.
by rewrite (Prop_irrelevance w hFLocal) subrr current_flat_norm_zero lte_fin.
Qed.
End MapSliceSmoothLimitZero.
