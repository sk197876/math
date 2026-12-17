(** Federer (1969), 4.3.16, pp. 456–457. Uniformly bounded
    preimages determine the germ of the image of the fixed cone.
    The difference term tends to zero by the compact mass bound. *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws
  TopDifferentialJetFamily EuclideanDistributionMeasureContext
  CurrentSpaces CurrentSupportGeometry CurrentSupportLinearUnion SmoothCompactSet
  FlatCurrentsUP IntegralCurrentClassesUP IntegralCurrentUnionInclusions IntegralCurrentLocalClasses
  LipschitzUP ProperMapUP CurrentProperOnContainingSet CurrentProperSupport
  CurrentLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardSealed
  CurrentTangentImageGerm CurrentTangentLocalFlat
  MapSliceLocalFlat CurrentIntegralFlatCompactGerm LocalFlatCurrentNeighbourhood
  LocalFlatCurrentProperImage CurrentTangentCompactImageConvergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentProperImageLimit.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n p d : nat.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation T i := (real_norm_metric_space (hN i)).
Local Notation I i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) => @norm_full_domain_interior R (X i) (N i) x).
Local Notation C i := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation Spt i := (@current_support R h2 i (Full i) (hFull i) d).
Local Notation LocalIF i := (@is_locally_integral_flat_current R h2 i (Full i) (hFull i) d).
Local Notation LocalFlat i := (@is_locally_flat_current R h2 i d (Full i) (hFull i)).
Local Notation Near i := (@local_flat_current_near R h2 i d (Full i) (hFull i)).
Local Notation IsLip f := (@is_locally_metric_lipschitz R (T n) (T p) (Full n) f).
Local Notation Range := (fun (_ : X n) (_ : True) => (Logic.I : True)).
Local Notation Id := (fun (_ : X n) (h : True) => h).
Local Notation Proper f := (is_proper_map
  (@current_map_on_containing_set R n p (Full n) (Full p) (Full n) Id f Range)).
Local Notation ProperOn f Q := (@is_current_proper_on_support R h2 n p d
  (Full n) (hFull n) (Full p) Q f Range).
Local Notation Img f hf Q hQ hp := (@CurrentLipschitzPushforward.value R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ hp).
Local Notation CImg f hf Q hQ := (@CurrentFlatLipschitzPushforward.value R h2 n p d
  (Full n) (Full p) (hFull n) (hFull p) f Range hf Q hQ).
Local Notation Ball M := [set x : T n | N n x <= M].
Local Notation Bound A f L := (@is_metric_lipschitz_bound R (T n) (T p) A f L).

Local Notation WholeProper f hF Q := (@local_flat_proper_on_support R h2 n p
  (Full n) (Full p) (hFull n) f Range hF d Q).

(** Source for [current_tangent_norm_compact_bound]: a compact
    index lies in a fixed source ball in the calculation of
    Federer 4.3.16, p. 457. *)
Lemma current_tangent_norm_compact_bound (K : smooth_compact_set (hN n) (Full n)) :
  exists M : R, 0 <= M /\ smooth_compact_carrier K `<=` Ball M.
Proof.
have hCI : @compact (I n) (smooth_compact_carrier K).
  have hC := continuous_compact
    (continuous_subspaceT (@euclidean_distribution_norm_to_inner R n)) (smooth_compact_is_compact K).
  by rewrite image_id in hC.
have [s hS] := @compact_norm_bounded R n (smooth_compact_carrier K) hCI.
exists (Num.max 0 s); split; first by rewrite le_max lexx.
move=> x hx; apply: le_trans (hS x hx) _.
by rewrite le_max lexx orbT.
Qed.

(** Source for [current_tangent_proper_image_limit]: the two
    terms \(g_{j\#}(S_j-C)\) and \(g_{j\#}C\) in the
    computation in Federer 4.3.16, p. 457. The conditions on
    preimages, the compact Lipschitz bound and uniform convergence
    are stated here before specializing to the rescaled maps. *)
Theorem current_tangent_proper_image_limit
    (g : nat -> X n -> X p) (f : X n -> X p)
    (hg : forall j, IsLip (g j)) (hf : IsLip f)
    (hPg : forall j, Proper (g j)) (hPf : Proper f)
    (S : nat -> C n) (Q : C n) (hS : forall j, LocalFlat n (S j))
    (hQ : LocalIF n Q) (hQL : LocalFlat n Q) :
  (forall W : set (T p), open W -> compact (closure W) ->
    exists (O : set (T n)) (K : smooth_compact_set (hN n) (Full n)) (i : nat),
      open O /\ closure O `<=` @interior (T n) (smooth_compact_carrier K) /\
      (forall x, W (f x) -> O x) /\ (forall j, (i<=j)%N -> forall x, W (g j x) -> O x)) ->
  (forall M, 0 <= M -> exists (L : R) (i : nat), 1 <= L /\
    Bound (Ball M) f L /\ forall j, (i<=j)%N -> Bound (Ball M) (g j) L) ->
  (forall M e, 0 <= M -> 0 < e -> exists i : nat,
    forall j, (i<=j)%N -> forall x, Ball M x -> N p (g j x-f x) <= e) ->
  (forall O : set (T n), open O -> compact (closure O) -> forall delta : R, 0 < delta ->
    exists i, forall j, (i<=j)%N -> Near n O delta (S j-Q)) ->
  forall W : set (T p), open W -> compact (closure W) -> forall delta : R, 0 < delta ->
    exists i, forall j, (i<=j)%N ->
      Near p W delta
        (Img (g j) (hg j) (S j) (hS j) (WholeProper (g j) (hPg j) (S j))-
         Img f hf Q hQL (WholeProper f hPf Q)).
Proof.
move=> hPre hBound hUniform hLimit W hW hWC delta hDelta.
have [O [K [i [hO [hOK [hPreF hPreG]]]]]] := hPre W hW hWC.
have hOK' : closure O `<=` smooth_compact_carrier K :=
  subset_trans hOK (@interior_subset (T n) (smooth_compact_carrier K)).
have hOC : compact (closure O) := @subclosed_compact (T n) (closure O)
  (smooth_compact_carrier K) (@closed_closure (T n) O) (smooth_compact_is_compact K) hOK'.
have [M [hM hK]] := current_tangent_norm_compact_bound K.
have [L [b [hL [hLF hLG]]]] := hBound M hM.
pose eps := delta/2.
have heps : 0 < eps by rewrite /eps divr_gt0 ?ltr0n.
pose eta := eps/L^+d.+1.
have hL0 : 0 < L := lt_le_trans ltr01 hL.
have heta : 0 < eta := divr_gt0 heps (exprn_gt0 _ hL0).
have [u hU] := hLimit O hO hOC eta heta.
have [P [[J hPJ] hPQ]] := @integral_flat_compact_germ R h2 n d (Full n) (hFull n) Q K hQ.
have hPF := @integral_flat_current_is_flat R h2 n d (Full n) (hFull n) P (ex_intro _ J hPJ).
have hPL := @map_slice_flat_locally_flat R h2 n (Full n) (hFull n) d P hPF.
have [M' [hM' hJ]] := current_tangent_norm_compact_bound J.
have [L' [b' [hL' [hLF' hLG']]]] := hBound M' hM'.
have [e [he hNear]] := @current_tangent_compact_image_uniform_near R h2 n p d
  J P hPJ hPF M' L' eps hM' hJ hL' heps.
have [v hV] := hUniform M' e hM' he.
exists (maxn i (maxn b (maxn u (maxn b' v))))=> j.
rewrite !geq_max=> /andP [hi /andP [hb /andP [hu /andP [hb' hv]]]].
pose hpg Q0 := WholeProper (g j) (hPg j) Q0.
pose hpf Q0 := WholeProper f hPf Q0.
pose A := Img (g j) (hg j) (S j) (hS j) (hpg (S j)).
pose B := Img (g j) (hg j) Q hQL (hpg Q).
pose D := Img f hf Q hQL (hpf Q).
have hLGK : Bound (smooth_compact_carrier K) (g j) L.
  have h := hLG j hb.
  split; first exact: h.1.
  by move=> x y hx hy; exact: h.2 x y (hK x hx) (hK y hy).
have hAB : Near p W eps (A-B).
  have h := @local_flat_image_near_on_compact R h2 n p (Full n) (Full p) (hFull n) (hFull p)
    (g j) Range (hg j) (hPg j) d W O K eps L hO hOK
    (fun x _ => @hPreG j hi x) hL hLGK Q (S j) hQL (hS j) (hU j hu).
  exact: h.
pose G := CImg (g j) (hg j) P hPF.
pose F := CImg f hf P hPF.
have hBF : Near p W eps (G-F).
  exact: (@hNear f (g j) hf (hg j) hLF' (hLG' j hb') (hV j hv) W).
have hAvoid (a : X n -> X p) : (forall x, W (a x) -> O x) ->
    forall x, Spt n (Q-P) x -> ~ W (a x).
  by move=> hA x hx hX; exact: hPQ x hx (hOK' x (subset_closure (hA x hX))).
have hGermG := @current_tangent_image_germ R h2 n p d (g j) (hg j)
  Q P hQL hPL hPF (hpg Q) (hpg P) W (hAvoid (g j) (@hPreG j hi)).
have hGermF := @current_tangent_image_germ R h2 n p d f hf
  Q P hQL hPL hPF (hpf Q) (hpf P) W (hAvoid f hPreF).
have hGerm : Spt p (B-D-(G-F)) `<=` ~` W.
  have eBD : B-D-(G-F) = (-1:R) *: (D-F)+(B-G).
    rewrite scaleN1r !opprB -!addrA.
    by rewrite [F + (-D + (B + -G))]addrCA [F + (B + -G)]addrCA
      [(-D) + (B + (F + -G))]addrCA.
  rewrite eBD.
  move=> y /(@current_support_linear_union R h2 p d (Full p) (hFull p)
    (-1) (D-F) (B-G)) [hy|hy]; [exact: hGermF y hy|exact: hGermG y hy].
have hBD := @current_local_flat_near_replace R h2 p d W eps (B-D) (G-F) hGerm hBF.
have hAD := @local_flat_current_near_add R h2 p d (Full p) (hFull p) W eps eps (A-B) (B-D) hAB hBD.
by rewrite /eps -splitr addrA subrK in hAD.
Qed.
End CurrentTangentProperImageLimit.
