(** Federer (1969), 4.1.29, p. 387: choose a scalar function
    which is one on the prescribed closed C and zero off the open W.
    For the printed class-n separator, apply Whitney's theorem 3.1.14
    to constant polynomial jets on the two disjoint closed sets.
    A second proof uses the smooth partition of 3.1.13, pp. 224–225,
    for the cover {W, complement C}. It gives one separator of
    all orders on any finite-dimensional normed space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  finmap functions classical_sets reals constructive_ereal topology lra.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws LinearBasis NormRegularity NormRegularityOperations
  NormRegularityLocallyFiniteSum CompactSupportFunctionUP
  FiniteNormSmoothPartitionExistence SmoothCompactPartitionUP
  NormLocallyFiniteFamilyUP FiniteFamilySumUP FiniteFamilySumSealed
  Hom GrassmannAbbreviations EuclideanInnerProduct InnerNorm InnerMetric
  HilbertFormCompactness InnerOwnNormTopology HomeomorphismUP
  CompactDisjointLipschitzUnion ExtendedSupremumUP PolynomialFunctions
  PolynomialRepresentations PolynomialTaylor SymmetricForms SymmetricFormZero
  SymmetricOperatorBoundary FlatWhitneyPolynomial ContinuousMultilinearUP
  ContinuousMultilinearSealed NormHigherDifferentialUP NormHigherSymmetricFormUP
  WhitneyModulusUP WhitneyExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [finite_norm_smooth_closed_open_separation]: the
    auxiliary scalar function in 4.1.29, p. 387. The closed set
    can be unbounded or empty. All smoothness is on the whole source;
    no compact support of this separating function is asserted. *)
Theorem finite_norm_smooth_closed_open_separation (R : realType)
    (X : lmodType R) (NX : X -> R) (hNX : is_real_norm NX)
    n (b : 'I_n -> X) (hb : is_basis b)
    (C W : set (real_norm_metric_space hNX)) :
  closed C -> open W -> C `<=` W ->
  exists psi : X -> R,
    norm_class_all_orders hNX (@scalar_absolute_value_norm R) setT psi /\
    (forall x, C x -> psi x = 1) /\
    (forall x, ~ W x -> psi x = 0).
Proof.
move=> hC hW hCW.
pose MX := real_norm_metric_space hNX.
pose Phi : set (set MX) := [set V | V = W \/ V = ~` C].
have hPhi : forall V, Phi V -> open V.
  by move=> V [->|->]; [exact: hW | exact: closed_openC hC].
have hCover : (\bigcup_(V in Phi) V) = (setT : set MX).
  apply: funext=> x; apply: propext; split; first by move=> _.
  move=> _; case: (pselect (W x))=> [hx|hx].
  - exists W; first by left.
    exact: hx.
  - exists (~` C); first by right.
    by move=> hCx; exact: hx (hCW x hCx).
have [J [I [v [_ [hPart hRef]]]]] :=
  @finite_norm_smooth_partition_exists R X NX hNX n b hb Phi hPhi.
rewrite hCover in hPart.
pose Chosen j : Prop :=
  @real_function_support R MX (v j) `<=` W.
pose u j x : R := if asbool (Chosen j) then v j x else 0.
have hUClass j (hj : I j) k :
    norm_class hNX (@scalar_absolute_value_norm R) setT (u j) k.
  case hSelect : (asbool (Chosen j)).
  - have hFunction : u j = v j.
      by apply: funext=> x; rewrite /u hSelect.
    rewrite hFunction.
    exact: (@smooth_partition_global_class R X NX hNX setT J I v hPart j hj k).
  - have hFunction : u j = (fun _ : X => 0).
      by apply: funext=> x; rewrite /u hSelect.
    rewrite hFunction.
    exact: (@norm_class_constant R X R^o NX (fun t : R^o => `|t|)
      hNX (@scalar_absolute_value_norm R) setT 0 k
      (fun x _ => @norm_full_domain_interior R X NX x)).
have hULocal : is_norm_locally_finite_function_family NX setT I u.
  move=> a _.
  have [O [hOa [hOT [hO [F [hFI hF]]]]]] :=
    @smooth_partition_locally_finite R X NX hNX setT J I v hPart a Logic.I.
  exists O; split; first exact: hOa.
  split; first exact: hOT.
  split; first exact: hO.
  exists F; split; first exact: hFI.
  move=> x hx j hj hNot.
  by rewrite /u (hF x hx j hj hNot); case: (asbool (Chosen j)).
pose hUFinite := @norm_locally_finite_active_family R X
  [the zmodType of R^o] J NX setT I u hULocal.
pose psi := @FiniteFamilySum.value X J [the zmodType of R^o]
  setT I u hUFinite.
have hPsi := @FiniteFamilySum.laws X J [the zmodType of R^o]
  setT I u hUFinite.
fold psi in hPsi.
have hZeroUnchosen j (hj : I j) (hNotChosen : ~ Chosen j)
    x (hx : C x) : v j x = 0.
  have [V [[hVW|hVC] hSupport]] := hRef j hj.
  - exfalso; apply: hNotChosen.
    by move=> y hy; rewrite -hVW; exact: hSupport y hy.
  - apply: (@real_function_zero_off_support R MX (v j) x)=> hIn.
    have hNotC := hSupport x hIn.
    rewrite hVC in hNotC.
    exact: hNotC hx.
have hOnC x (hx : C x) j (hj : I j) : u j x = v j x.
  case hSelect : (asbool (Chosen j)); first by rewrite /u hSelect.
  have hNotChosen : ~ Chosen j.
    move=> hChosen.
    have hBool : asbool (Chosen j) by apply/asboolP; exact: hChosen.
    by move: hBool; rewrite hSelect.
  by rewrite /u hSelect (@hZeroUnchosen j hj hNotChosen x hx).
have hOffW x (hx : ~ W x) j (hj : I j) : u j x = 0.
  case hSelect : (asbool (Chosen j)); last by rewrite /u hSelect.
  have hChosen : Chosen j by apply/asboolP; exact: hSelect.
  rewrite /u hSelect.
  apply: (@real_function_zero_off_support R MX (v j) x)=> hIn.
  exact: hx (hChosen x hIn).
exists psi; split.
- move=> k.
  exact: (@norm_class_locally_finite_sum R X R^o J NX
    (fun t : R^o => `|t|) hNX (@scalar_absolute_value_norm R)
    setT I u psi k hULocal hPsi (fun j hj => @hUClass j hj k)).
- split.
  + move=> x hx.
    have [F [hFI hF]] := @norm_locally_finite_active_family R X
      [the zmodType of R^o] J NX setT I v
      (@smooth_partition_locally_finite R X NX hNX setT J I v hPart) x Logic.I.
    have hUF j (hj : I j) (hNot : j \notin F) : u j x = 0.
      by rewrite (@hOnC x hx j hj); exact: hF j hj hNot.
    have hValue : psi x = \sum_(j <- F) u j x := @hPsi x Logic.I F hFI hUF.
    have hOne : 1 = \sum_(j <- F) v j x :=
      @smooth_partition_sum_one R X NX hNX setT J I v hPart x Logic.I F hFI hF.
    rewrite hValue hOne; apply: eq_big_seq=> j hj.
    exact: (@hOnC x hx j (hFI j hj)).
  + move=> x hx.
    have [F [hFI hF]] := hUFinite x Logic.I.
    have hValue : psi x = \sum_(j <- F) u j x := @hPsi x Logic.I F hFI hF.
    rewrite hValue; apply: big1_seq=> j hj.
    exact: (@hOffW x hx j (hFI j hj)).
Qed.

Section EuclideanWhitneySeparation.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation XI:=(inner_metric_space (@euclidean_inner_productP R n)).
Local Notation N:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hN:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XN:=(real_norm_metric_space hN).
Local Notation Abs:=(fun t:R^o=>`|t|).
Local Notation hAbs:=(@scalar_absolute_value_norm R).
Local Notation Z:=(fun i=>@ContinuousMultilinear.space R i X R^o N Abs hN hAbs).
Local Notation ev:=(fun i=>@ContinuousMultilinear.evaluation R i X R^o N Abs hN hAbs).
Local Notation ZN:=(fun i=>@ContinuousMultilinear.norm R i X R^o N Abs hN hAbs).

(** Source for [euclidean_whitney_closed_open_separation]: Federer
    4.1.29, p. 387, applies 3.1.14, p. 225, in order n to prescribe
    the values one on C and zero outside W. The same proof works at
    each specified finite order. On a compact subset of their union,
    sufficiently close points lie on the same side and thus have
    identical prescribed constant polynomials. *)
Theorem euclidean_whitney_closed_open_separation k (C W:set XN):
  closed C -> open W -> C `<=` W ->
  exists psi:X->R, norm_class hN hAbs setT psi k /\
    (forall x,C x->psi x = 1) /\ (forall x,~W x->psi x = 0).
Proof.
move=>hC hW hCW.
pose B:set XI:=~` W.
pose A:set XI:=C `|` B.
have hClosedInner (H:set XN) (hH:closed H):@closed XI H.
  apply:(@preimage_closed [the topologicalType of XI] [the topologicalType of XN]
    (fun x:XI=>(x:XN)) H);last exact:hH.
  move=>x _;exact:(@homeomorphism_continuous _ _ _ _
    (inner_own_norm_homeomorphism (@euclidean_inner_productP R n)) x).
have hCI:@closed XI C:=@hClosedInner C hC.
have hBI:@closed XI B:=@hClosedInner B (open_closedC hW).
have hAB:@closed XI A:=closedU hCI hBI.
pose phi (x:XI):R:=if asbool (C x) then 1 else 0.
have hOn x (hx:C x):phi x = 1 by rewrite /phi (asboolT hx).
have hOff x (hx:B x):phi x = 0.
  have hNot:~C x by move=>hCx;exact:(hx (@hCW x hCx)).
  by rewrite /phi (asboolF hNot).
have [Q hQ]:=choice (fun t:R=>@flat_whitney_constant_polynomial_exists R X R^o t).
pose P (x:XI):=Q (phi x).
have hJets:@is_whitney_jet_family R n R^o Abs k P A.
  split;first exact:hAB.
  split;first by move=>x _;rewrite /P (hQ (phi x)).2.1 leq0n.
  move=>L hLA hL epsilon hEpsilon.
  have hDisjoint (x:XI) (hx:(L `&` C) x) (hBx:B x):False:=
    hBx (@hCW x hx.2).
  have [r [hr hSep]]:=@compact_disjoint_metric_separation R XI (L `&` C) B
    (compact_closedI hL hCI) hBI hDisjoint.
  have hHalf:0<r/2 by rewrite divr_gt0 // ltr0n.
  have hStrict:r/2<r by lra.
  have hSame (x y:XI) (hx:L x) (hy:L y) (hxy:mdist x y<r):phi x=phi y.
    case:(@hLA x hx)=>[hCx|hBx];case:(@hLA y hy)=>[hCy|hBy].
    - by rewrite (@hOn x hCx) (@hOn y hCy).
    - have hBound:=@hSep x y (conj hx hCx) hBy.
      by rewrite leNgt hxy in hBound.
    - have hBound:=@hSep y x (conj hy hCy) hBx.
      by rewrite (metric_sym y x) leNgt hxy in hBound.
    - by rewrite (@hOff x hBx) (@hOff y hBy).
  exists (r/2);split;first exact:hHalf.
  move=>d hd hdr;apply:(extended_supremum_least (@whitney_modulusP R n R^o Abs k P L d)).
  move=>v [[i [x [y [q [hi [hx [hy [hPos [hDist [hNorm hValue]]]]]]]]]]|->].
  - have hxy:mdist (x:XI) y<r.
      change (is_true (N (x-y)<r)).
      exact:le_lt_trans (le_trans hDist hdr) hStrict.
    have hEqual : P x = P y by rewrite /P (@hSame x y hx hy hxy).
    have hDifference (p1 p2 : PolynomialFunction X R^o) (e : p1 = p2) :
        polynomial_taylor_coefficient p1 i y - polynomial_taylor_coefficient p2 i y = 0.
      by subst p2; rewrite subrr.
    have hNormZero:@whitney_difference_norm R n R^o Abs P i x y=0%E.
      by rewrite /whitney_difference_norm (@hDifference _ _ hEqual)
        (symmetric_operator_zero hN.1 hAbs.1).
    have hq:q=0:=EFin_inj (eq_trans (esym hNorm) hNormZero).
    by rewrite hValue hq !mul0r lee_fin;exact:ltW hEpsilon.
  - by rewrite lee_fin;exact:ltW hEpsilon.
have hZ i:is_continuous_multilinear_space N Abs (@ev i) (@ZN i).
  exact:ContinuousMultilinear.laws.
have [g [hG hTrace]]:=@federer_3_1_14 R n R^o Abs hAbs Z ev ZN hZ k A P hJets.
have hBoundary x (hx:A x):g x=phi x.
  have [z [hz hEval]]:=@hTrace x hx 0%N (leq0n k).
  have hValue:=hEval [ffun i:'I_0=>(0:X)].
  have hCoefficient:polynomial_taylor_coefficient (P x) 0 x =
      @zero_sform R X R^o (phi x) :=
    (hQ (phi x)).2.2.1 x.
  rewrite hCoefficient zero_sformE in hValue.
  exact:eq_trans (esym hz.2) hValue.
exists g;split;first exact:hG.
split.
- move=>x hx;exact:eq_trans (@hBoundary x (or_introl hx)) (@hOn x hx).
- move=>x hx;exact:eq_trans (@hBoundary x (or_intror hx)) (@hOff x hx).
Qed.
End EuclideanWhitneySeparation.
