(** Federer (1969), 4.2.26, p. 428 (proof details for "||S_r||^nu(U ~
    E_r) = 0 = ||T - S_r||^nu(E_r)").  Supporting lemmas:
    [nu_rect_step] (a rectifiable approximant G in R_(m,H)(U) yields an
    integral approximant P in I_(m,H)(U), by the M density of p. 426);
    for a Lipschitzian u the compact level pieces E restricted
    {u <= c} and E restricted {c <= u} ([nu_level_le_index],
    [nu_level_ge_index]), their interior points
    ([nu_interior_sublevel], [nu_interior_superlevel]), and the support
    of T - T restricted E_r = T restricted {u > r}
    ([nu_superlevel_support]). *)

From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology num_normedtype
  normedtype ereal lra ring.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws NormOpenTopology InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP LipschitzBasic LipschitzConstant MetricLocalLipschitzContinuity
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentSupportGeometry
  CurrentMassSealed CurrentMassBasic CurrentIntegrationCriterion
  CurrentMeasurableRestriction CurrentSlicesUP CurrentSliceFlatLength
  CurrentVariationSubadditive NormBoundedLinearTopology
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentFiniteSums RectifiableImageIntegral
  AdmissibleDeformationRectifiableIndex
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  FlatChainsModNuSize
  FlatChainsModNuSlice FlatChainsModNuMass FlatChainsModNuMassApprox.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NuSublevelLevels.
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
Local Notation Index:=(smooth_compact_set hNX U).
Local Notation Int A x:=(norm_domain_interior NX A x).
Local Notation C p:=(@current_space R h2 n U hU p).
Local Notation M p T:=(@CurrentMass.value R h2 n p U hU T).
Local Notation spt p T:=(@current_support R h2 n U hU p T).
Local Notation reprC p T:=
  (@is_integration_representable_current R h2 n p U hU T).
Local Notation RectIn E p T:=
  (@is_rectifiable_current_supported_in R h2 n p U hU E T).
Local Notation IntgIn E p T:=
  (@is_integral_current_supported_in R h2 n U hU p E T).
Local Notation Fnu E p T:=(@nu_flat_size R h2 n U hU E nu p T).
Local Notation Mnu p T:=(@nu_mass R h2 n U hU nu p T).

(** Source for [nu_rect_step]: Federer 4.2.26, p. 426, "moreover
    I_(m,H)(U) is M dense in R_(m,H)(U)", used on p. 428 for the
    rectifiable currents R_i restricted E_r.  Supporting lemma: if G in
    R_(m,H)(U), H c E, F^nu_E(Y - G) <= e and M(G) <= M^nu(Y) + e,
    then some P in I_(m,H)(U) has F^nu_E(Y - P) <= 2e and M(P) <=
    M^nu(Y) + 2e (F^nu_E(G - P) <= M(G - P) < e). *)
Lemma nu_rect_step (H E:Index) m (Y G:C m) (e:R):
  smooth_compact_carrier H `<=` smooth_compact_carrier E->
  RectIn H m G->(Fnu E m (Y-G)<=e%:E)%E->(M m G<=Mnu m Y+e%:E)%E->0<e->
  exists P:C m,IntgIn H m P/\(Fnu E m (Y-P)<=(e+e)%:E)%E/\
    (M m P<=Mnu m Y+(e+e)%:E)%E.
Proof.
move=>hHE hG hF hM he.
have [P [hP hPM]]:=integral_current_mass_dense_in_rectifiable hG he.
exists P; split=>//.
have hPr:RectIn H m P:=integral_current_is_rectifiable_supported hP.
have hGP:RectIn E m (G-P).
  exact: (@rectifiable_current_compact_monotone R h2 n U hU H E hHE m (G-P)
    (rectifiable_current_subtract hG hPr)).
split.
  have ->:Y-P=(Y-G)+(G-P) by rewrite addrA subrK.
  apply: le_trans (@nu_flat_size_add_any R h2 n U hU nu E m _ _) _.
  rewrite EFinD; apply: leeD=>//.
  apply: le_trans (nu_flat_size_le_rect_mass nu hGP) _.
  exact: ltW.
have ->:P=G+(P-G) by rewrite addrC subrK.
apply: le_trans (current_mass_subadditive _ _) _.
rewrite -opprB current_mass_negate EFinD addeA.
by apply: leeD=>//; exact: ltW.
Qed.

Variable u:X->R.
Hypothesis hLip:@is_metric_lipschitz R XT (real_line_metric R) setT u.
(** Source for [hu]: u is Lipschitzian, hence continuous, as needed for
    the slices of 4.2.1, p. 395, used in 4.2.26, p. 427.  Local
    abbreviation. *)
Let hu:continuous (u:XT->real_line_metric R):=
  metric_local_lipschitz_continuous_whole (metric_lipschitz_is_local hLip).
Local Notation res p T hT r:=(@current_measurable_restriction R h2 n p U hU
  T hT (@current_slice_closed_sublevel R n U u r)
  (@current_slice_closed_sublevel_measurable R h2 n U hU u hu p T hT r)).
Local Notation sup p T hT r:=(@current_measurable_restriction R h2 n p U hU
  T hT (@current_slice_strict_superlevel R n U u r)
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu p T hT r)).

(** Source for [nu_interior_sublevel]: Federer 4.2.26, p. 427, "K c Int
    C", for the pieces of C cut by E_r = {x: u(x) <= r}.  Supporting
    lemma: if x in Int A and u(x) < c, then x in Int (A restricted {u <=
    c}) (3.1.1 balls; u continuous). *)
Lemma nu_interior_sublevel (A:set X) x (c:R):
  Int A x->u x<c->Int (A `&` [set y|u y<=c]) x.
Proof.
move=>hA hx; apply/(norm_domain_interior_neighbourhood hNX).
have hA':=(norm_domain_interior_neighbourhood hNX A x).1 hA.
have hop:@open XT [set y|u y<c].
  exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_lt R c)).
have hV:nbhs (x:XT) [set y|u y<c] by apply: open_nbhs_nbhs; split.
apply: filterS (filterI hA' hV)=>y [hy1 hy2]; split=>//.
exact: ltW.
Qed.

(** Source for [nu_interior_superlevel]: as for
    [nu_interior_sublevel], Federer 4.2.26, p. 428, for U ~ E_r.
    Supporting lemma: if x in Int A and c < u(x), then x in Int (A
    restricted {c <= u}). *)
Lemma nu_interior_superlevel (A:set X) x (c:R):
  Int A x->c<u x->Int (A `&` [set y|c<=u y]) x.
Proof.
move=>hA hx; apply/(norm_domain_interior_neighbourhood hNX).
have hA':=(norm_domain_interior_neighbourhood hNX A x).1 hA.
have hop:@open XT [set y|c<u y].
  exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R c)).
have hV:nbhs (x:XT) [set y|c<u y] by apply: open_nbhs_nbhs; split.
apply: filterS (filterI hA' hV)=>y [hy1 hy2]; split=>//.
exact: ltW.
Qed.

(** Source for [nu_level_le_compact]: Federer 4.2.26, p. 427, "E_r =
    {x: u(x) <= r}"; supporting lemma: E restricted {u <= c} is compact
    for compact E (closed subset, u continuous). *)
Lemma nu_level_le_compact (E:Index) (c:R):
  compact [set x:XT|smooth_compact_carrier E x/\u x<=c].
Proof.
have hcl:closed [set x:XT|u x<=c].
  rewrite (_:[set x:XT|u x<=c]=~` [set x|c<u x]).
    rewrite closedC.
    exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_gt R c)).
  apply/seteqP; split=>y /=; rewrite leNgt; first by move/negP=>h.
  by move=>h; apply/negP.
exact: compact_closedI (smooth_compact_is_compact E) hcl.
Qed.

(** Source for [nu_level_ge_compact]: Federer 4.2.26, p. 428, "U ~
    E_r"; supporting lemma: E restricted {c <= u} is compact. *)
Lemma nu_level_ge_compact (E:Index) (c:R):
  compact [set x:XT|smooth_compact_carrier E x/\c<=u x].
Proof.
have hcl:closed [set x:XT|c<=u x].
  rewrite (_:[set x:XT|c<=u x]=~` [set x|u x<c]).
    rewrite closedC.
    exact: ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_lt R c)).
  apply/seteqP; split=>y /=; rewrite leNgt; first by move/negP=>h.
  by move=>h; apply/negP.
exact: compact_closedI (smooth_compact_is_compact E) hcl.
Qed.

(** Source for [nu_level_le_index]: Federer 4.2.26, p. 427, "E_r =
    {x: u(x) <= r}".  Definition: the compact subset E restricted {u <=
    c} of U, as an index of F^nu and I_(m,.)(U). *)
Definition nu_level_le_index (E:Index) (c:R):Index:=
  @Build_smooth_compact_set R X NX hNX U
    [set x|smooth_compact_carrier E x/\u x<=c]
    (fun x hx=>smooth_compact_in_domain E x hx.1) (@nu_level_le_compact E c).

(** Source for [nu_level_ge_index]: Federer 4.2.26, p. 428, "U ~ E_r".
    Definition: the compact subset E restricted {c <= u} of U. *)
Definition nu_level_ge_index (E:Index) (c:R):Index:=
  @Build_smooth_compact_set R X NX hNX U
    [set x|smooth_compact_carrier E x/\c<=u x]
    (fun x hx=>smooth_compact_in_domain E x hx.1) (@nu_level_ge_compact E c).

(** Source for [nu_superlevel_support]: Federer 4.2.26, p. 428, "||R_i||
    - ||R_i restricted E_r|| = ||R_i - R_i restricted E_r||".
    Supporting lemma: R - R restricted E_r = R restricted {u > r}
    (4.1.7) is supported in spt R restricted {u >= r}. *)
Lemma nu_superlevel_support p (Y:C p) (hY:reprC p Y) r:
  spt p (Y-res p Y hY r) `<=` [set x|spt p Y x/\r<=u x].
Proof.
have e:=nu_flat_sublevel_pair hLip hY r.
have ->:Y-res p Y hY r=sup p Y hY r by rewrite {1}e addrC addKr.
move=>x hx; split.
  exact: current_measurable_restriction_support_subset hx.
case: (leP r (u x))=>// hlt; exfalso; apply: hx.2.
exists [set y|u y<r]; split; last exact: hlt.
split.
- exact ((@continuousP XT (real_line_metric R) _).1 hu _ (@open_lt R r)).
- move=>phi hPhi.
  apply: current_measurable_restriction_test_outside=>z hz.
  have hlow:u (set_val z)<r:=hPhi _ hz.
  by move=>hgt; have:=lt_trans hlow hgt; rewrite ltxx.
Qed.

End NuSublevelLevels.
