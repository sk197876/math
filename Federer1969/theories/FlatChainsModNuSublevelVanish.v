(** Federer (1969), 4.2.26, p. 428: "||S_r||^nu(U ~ E_r) = 0 = ||T -
    S_r||^nu(E_r) because ||R_i restricted E_r|| and ||R_i|| - ||R_i
    restricted E_r|| = ||R_i - R_i restricted E_r|| converge weakly to
    ||S_r||^nu and ||T - S_r||^nu".  The parts proved here without the
    condition ||T||^nu u^-1{r} = 0: ||S||^nu{u > r} = 0 and ||T -
    S||^nu{u < r} = 0 for every F^nu_C limit S of R_i restricted E_r.
    Proof detail (a drafting choice, not forced): the weak convergence
    is obtained through integral currents in
    I_(m,C restricted {u <= r + delta})(U) close in mass
    ([nu_rect_step], [nu_variation_vanish]), delta = 1/(k+1). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets cardinality reals constructive_ereal topology
  num_normedtype normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet SmoothCompactNeighbourhoods FiniteCoordinates CurrentDomain
  CurrentSpaces CurrentSupportGeometry CurrentMassSealed CurrentMassBasic
  CurrentIntegrationCriterion CurrentMeasurableRestriction CurrentSlicesUP
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  AdmissibleDeformationRectifiableIndex IntegralCurrentClassesUP
  IntegralCurrentAlgebra IntegralCurrentInclusions IntegralCurrentMonotone
  FlatChainsModNuSize FlatChainsModNuSlice FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuMass FlatChainsModNuMassApprox
  FlatChainsModNuSublevelLimit FlatChainsModNuSublevelComplement
  FlatChainsModNuVariationUnique FlatChainsModNuSplit
  FlatChainsModNuSplitVanish FlatChainsModNuSublevelLevels.
From Federer Require Import MeasureUP MeasureBasic MeasureAlmostBasic
  RadonMeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSublevelVanish.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable nu:nat.
Local Notation UT:=(current_domain R n U).
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IFIn E p T:=
  (@is_integral_flat_current_supported_in R h2 n U hU p E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation GIF p T:=(@is_integral_flat_current R h2 n U hU p T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).
Local Notation nuvar p Y:=(@nu_variation R h2 n U hU nu p Y).
Local Notation Un E E':=(@smooth_compact_union R X NX hNX U E E').
Local Notation hcont hLip:=
  (metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip)).
Local Notation res u hLip p T hT r:=(@current_measurable_restriction R h2 n p
  U hU T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u (hcont hLip) p
    T hT r)).

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
Variables K CC:Index.
Hypothesis hKC:forall x,smooth_compact_carrier K x->
  Int (smooth_compact_carrier CC) x.
Variable m:nat.
Variable Rs:nat->C m.
Hypothesis hRI:forall i,IntgIn K m (Rs i).
Variable hRr:forall i,reprC m (Rs i).
Variable T:C m.
Hypothesis hT:GIF m T.
Hypothesis hTK:forall x,spt m T x->Int (smooth_compact_carrier K) x.

(** Source for [nu_sublevel_part_vanish]: Federer 4.2.26, p. 428,
    "||S_r||^nu(U ~ E_r) = 0 = ||T - S_r||^nu(E_r) because ||R_i
    restricted E_r|| and ||R_i|| - ||R_i restricted E_r|| = ||R_i - R_i
    restricted E_r|| converge weakly to ||S_r||^nu and ||T -
    S_r||^nu".  Supporting lemma: for every F^nu_C limit S in
    F_(m,C)(U) of R_i restricted E_r, ||S||^nu{x: u(x) > r} = 0 and
    ||T - S||^nu{x: u(x) < r} = 0 (the level set u^-1{r} is treated with
    Delta). *)
Lemma nu_sublevel_part_vanish r (S:C m):
  (Mnu m T< +oo)%E->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu K m (Rs i-T)<=e%:E)%E)->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (M m (Rs i)<=Mnu m T+e%:E)%E)->
  IFIn CC m S->
  (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
    (Fnu CC m (S-res u hLip m (Rs i) (hRr i) r)<e%:E)%E)->
  nuvar m S [set x:UT|r<u (set_val x)]=0%E/\
  nuvar m (T-S) [set x:UT|u (set_val x)<r]=0%E.
Proof.
move=>hMT hRF hRM hS hSlim.
pose g i:=res u hLip m (Rs i) (hRr i) r.
have [CC' hCC']:=@smooth_compact_neighbourhood_exists R X NX hNX n
  (@coordinate_basis R n) (@coordinate_basisP R n) U hU CC.
pose KB:=Un CC CC'.
have hint (Y:C m):IFIn CC m Y->
    GIF m Y/\(forall x,spt m Y x->Int (smooth_compact_carrier KB) x).
  move=>hY; split; first by exists CC.
  move=>x hx; apply: (nu_interior_mono (A:=smooth_compact_carrier CC')).
    by move=>y hy; right.
  by apply: hCC'; exact: nu_flat_support_in hY x hx.
have hstep (H:Index) (Y:C m) (G:nat->C m):
    smooth_compact_carrier H `<=` smooth_compact_carrier CC->
    (forall i,RectIn H m (G i))->
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (Fnu CC m (Y-G i)<=e%:E)%E)->
    (forall e:R,0<e->exists N:nat,forall i,(N<=i)%N->
      (M m (G i)<=Mnu m Y+e%:E)%E)->
    forall eta:R,0<eta->exists P:C m,IntgIn H m P/\
      (Fnu KB m (Y-P)<=eta%:E)%E/\(M m P<=Mnu m Y+eta%:E)%E.
  move=>hHC hG hF hM eta heta.
  have he2:0<eta/2 by rewrite divr_gt0.
  have [N1 hN1]:=hF _ he2; have [N2 hN2]:=hM _ he2.
  have [P [hP [hPF hPM]]]:=nu_rect_step hHC (hG (maxn N1 N2))
    (hN1 _ (leq_maxl _ _)) (hN2 _ (leq_maxr _ _)) he2.
  have he:eta/2+eta/2=eta by rewrite -splitr.
  exists P; rewrite -he; split=>//; split=>//.
  by apply: le_trans hPF; exact: nu_flat_size_union_left.
have hKC':smooth_compact_carrier K `<=` smooth_compact_carrier CC.
  by move=>x hx; exact: (norm_domain_interior_member hNX (hKC hx)).
have hRK i:RectIn K m (Rs i).
  exact: integral_current_is_rectifiable_supported (hRI i).
have hsptK i x:spt m (Rs i) x->Int (smooth_compact_carrier CC) x.
  by move=>hx; apply: hKC; exact: (rectifiable_current_support (hRK i)).
split.
  have [hGS hSKB]:=hint S hS.
  have [hMS [hupS _]]:=
    nu_sublevel_mass_limit hKC hRI hT hTK hMT hRF hRM hS hSlim.
  have [hmS _]:=nu_variation_total hGS hMS.
  have hS0 (k:nat):nuvar m S [set x:UT|~smooth_compact_carrier
      (nu_level_le_index hLip CC (r+k.+1%:R^-1)) (set_val x)]=0%E.
    set H:=nu_level_le_index _ _ _.
    have hHC:smooth_compact_carrier H `<=` smooth_compact_carrier CC.
      by move=>x [].
    apply: (nu_variation_vanish (K:=KB)) hGS hSKB _ hMS.
      by move=>x [hx _]; left.
    apply: (hstep H S g hHC)=>//.
    - move=>i; apply: rectifiable_current_interior_index.
        by exists CC; exact: (nu_sublevel_rect hLip hKC hRI hRr i r).1.
      move=>x hx; apply: (nu_interior_sublevel hLip).
        apply: hsptK.
        exact: current_measurable_restriction_support_subset hx.
      apply: le_lt_trans ((@nu_flat_sublevel_support R h2 n U hU u hLip m (Rs i)
        (hRr i) r) x hx) _.
      by rewrite ltrDl invr_gt0 ltr0n.
    - by move=>e he; have [N hN]:=hSlim e he; exists N=>i hi;
        exact: ltW (hN i hi).
  apply: (measure_null_subset hmS (B:=\bigcup_(k in setT)
    [set x:UT|~smooth_compact_carrier
      (nu_level_le_index hLip CC (r+k.+1%:R^-1)) (set_val x)])).
    move=>x hx; have [k hk]:=ltr_add_invr hx.
    exists k=>//; move=>[_ hle].
    by move: (lt_le_trans hk hle); rewrite ltxx.
  exact: (@measure_null_countable_union R UT nat _ hmS setT _
    (countableP _) (fun k _=>hS0 k)).
have hTK':IFIn K m T:=federer_4_2_26_interior_integral_flat hT hTK.
have hTC:IFIn CC m T:=integral_flat_current_compact_monotone hKC' hTK'.
have hTS:IFIn CC m (T-S):=integral_flat_current_subtract_supported hTC hS.
have [hGTS hTSKB]:=hint (T-S) hTS.
have [_ [hMTS [hupTS _]]]:=
  nu_sublevel_complement_mass hKC hRI hT hTK hMT hRF hRM hS hSlim.
have [hmTS _]:=nu_variation_total hGTS hMTS.
have hopp E (A B:C m):Fnu E m (A-B)=Fnu E m (B-A).
  by rewrite -opprB (@nu_flat_size_opp R h2 n U hU E nu m).
have hT0 (k:nat):nuvar m (T-S) [set x:UT|~smooth_compact_carrier
    (nu_level_ge_index hLip CC (r-k.+1%:R^-1)) (set_val x)]=0%E.
  set H:=nu_level_ge_index _ _ _.
  have hHC:smooth_compact_carrier H `<=` smooth_compact_carrier CC.
    by move=>x [].
  apply: (nu_variation_vanish (K:=KB)) hGTS hTSKB _ hMTS.
    by move=>x [hx _]; left.
  apply: (hstep H (T-S) (fun i=>Rs i-g i) hHC)=>//.
  - move=>i; apply: rectifiable_current_interior_index.
      by exists CC; exact: (nu_sublevel_rect hLip hKC hRI hRr i r).2.
    move=>x hx; have [hx1 hx2]:=nu_superlevel_support hx.
    apply: (nu_interior_superlevel hLip); first exact: hsptK hx1.
    apply: lt_le_trans hx2.
    by rewrite ltrBlDr ltrDl invr_gt0 ltr0n.
  - move=>e he; have he2:0<e/2 by rewrite divr_gt0.
    have [N1 hN1]:=hRF _ he2; have [N2 hN2]:=hSlim _ he2.
    exists (maxn N1 N2)=>i hi.
    have ->:T-S-(Rs i-g i)=(T-Rs i)+(g i-S).
      by rewrite opprB addrACA [in RHS]addrACA (addrC (-S)).
    apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu CC m _ _) _.
    rewrite (splitr e) EFinD; apply: leeD.
      apply: le_trans (@nu_flat_size_mono R h2 n U hU nu K CC m _ hKC') _.
      by rewrite hopp; apply: hN1; exact: leq_trans (leq_maxl _ _) hi.
    rewrite hopp; apply: ltW; apply: hN2.
    exact: leq_trans (leq_maxr _ _) hi.
apply: (measure_null_subset hmTS (B:=\bigcup_(k in setT)
  [set x:UT|~smooth_compact_carrier
    (nu_level_ge_index hLip CC (r-k.+1%:R^-1)) (set_val x)])).
  move=>x hx; have [k hk]:=ltr_add_invr hx.
  exists k=>//; move=>[_ hle].
  by move: hle; rewrite lerBlDr leNgt hk.
exact: (@measure_null_countable_union R UT nat _ hmTS setT _
  (countableP _) (fun k _=>hT0 k)).
Qed.

End NuSublevelVanish.
