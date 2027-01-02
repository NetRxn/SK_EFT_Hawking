"""Propose a subject folder for every Lean module, from ordered name rules.

Usage: python3 propose_layout.py [REV] [OUT.tsv]   (run inside the repository; stdlib only)

Writes one row per module: old module, new module, lines. First matching rule wins. It fails on a
module no rule places, on two modules with one new name, and on names that differ only by case.
It moves nothing.
"""
import collections, io, re, subprocess, sys, tarfile

ROOT_OLD, ROOT_NEW = "SKEFTHawking", "NetRxn"
AT, MF, AN, QF, NF = ("Mathematics/" + x for x in
                      ("AlgebraicTopology", "Manifolds", "Analysis", "QuadraticForms", "NumberFields"))
PR = "Mathematics/Probability"
CT, QI, SM, QM, CM, QFT, RL, CO, AG, ME = (
    "CategoryTheory", "QuantumInformation", "StatisticalMechanics", "QuantumMechanics", "CondensedMatter",
    "QFT", "Relativity", "Cosmology", "AnalogGravity", "Meta")
GS = QI + "/GateSynthesis"

# (regex on the name below the root, folder, prefix to drop from the file name or "")
RULES = [
 # --- physics or category files whose names look like general mathematics (found from their imports)
 (r"APSEta\.", QFT + "/EtaInvariant", "APSEta."), (r"CartanFinal", GS + "/SolovayKitaev", ""),
 (r"GTCommut", CM + "/ChiralLatticeFermions", ""), (r"SO4W", RL + "/TetradCondensate", ""),
 (r"(Riccati|SmoothCyl)", RL + "/Singularities", ""), (r"RokhlinBridge", QFT + "/Anomalies", ""),
 (r"(AbelianSurgery|Surgery|WRT|FigureEight)", CT + "/ThreeManifolds", ""),
 (r"Basic$", QFT + "/SchwingerKeldysh", ""), (r"BeliefPropagation(?=.)", PR + "/BeliefPropagation", "BeliefPropagation"),
 (r"SymTFT\.(PinBordism|PinPlus|RP4|StiefelW|SpinZ4Bord|Smith)", MF + "/Bordism", "SymTFT."),
 # --- tooling and audits
 (r"(AtlasAttr|ExtractDeps|AxiomAudit|AxiomClosure|HypothesisAudit|KernelNoGos|ArrayHelpers|SpinSourceAudit|Phase6v|CommonOrigin)", ME, ""),
 (r"SymTFTAudit\.", ME + "/SymTFTAudit", "SymTFTAudit."), (r"CrossBridges\.", ME + "/CrossBridges", "CrossBridges."),
 # --- gate synthesis (today's FKLW folder)
 (r"FKLW\.RossSelinger\.", GS + "/RossSelinger", "FKLW.RossSelinger."),
 (r"FKLW\.RossSelingerLight", GS + "/RossSelinger", "FKLW."),
 (r"FKLW\.(CliffordCCZ|CCZ)", GS + "/CliffordCCZ", "FKLW."), (r"FKLW\.CliffordT", GS + "/CliffordT", "FKLW."),
 (r"FKLW\.TrappedIon|FKLW\.MSGate", GS + "/TrappedIon", "FKLW."), (r"FKLW\.ReadRezayi", GS + "/ReadRezayi", "FKLW."),
 (r"FKLW\.(Mukho|Toffoli)", GS + "/Toffoli", "FKLW."),
 (r"FKLW\.(Fib|AharonovArad|SU2kBraid|Rouabah|BinaryTetra)", GS + "/Anyons", "FKLW."),
 (r"FKLW\.", GS + "/SolovayKitaev", "FKLW."), (r"SolovayKitaevLength", GS + "/SolovayKitaev", ""),
 (r"(FibonacciUniv|FibonacciQu|FibonacciSex|TgateFib|CNOTBraid|GateCompilation|RouabahExplicit|IsingGates|Mat13K5)", GS + "/Anyons", ""),
 # --- quantum information
 (r"QuantumNetwork\.", QI + "/Networks", "QuantumNetwork."), (r"FaultTolerance\.", QI + "/FaultTolerance", "FaultTolerance."),
 (r"FaultTolerantUQC", QI + "/FaultTolerance", ""), (r"BPLDP", QI, ""), (r"Detection\.", QI + "/Detection", "Detection."),
 (r"(ChebyshevTN|LossyPair|MisalignedM|TransportKernelDual|QECHolo)", QI, ""),
 (r"(FiniteQubitPauli|FiniteHistory|FiniteReflected|FiniteStrategy|FiniteMemoryLift|FiniteProjectiveRepeat|FiniteRetained|AdaptiveRetained|StoppingRetained|ProperRetained|RetainedGibbsClock)", QI + "/RepeatedInstruments", ""),
 # --- algebraic topology
 (r"Singular", AT + "/SingularHomology", "Singular"), (r"Kummer", AT + "/KummerSurface", "Kummer"),
 (r"K3", AT + "/KummerSurface", ""), (r"Poincare", AT + "/PoincareDuality", ""), (r"IntPoincare", AT + "/PoincareDuality", ""),
 (r"(IntOrient|IntFund|IntCap)", AT + "/PoincareDuality", ""), (r"Intersection", AT + "/IntersectionForm", ""),
 (r"Sphere(?!.*Heat)", AT + "/Spheres", ""), (r"RP\d", AT + "/RealProjectiveSpace", ""),
 (r"(A1|Joker|Ksp|MModule|MResolution|Steenrod|SpinZ4|ExtB|ChangeOfRings)", AT + "/SteenrodExt", ""),
 (r"(Bockstein|IntegralBock|Wu|Cellular|ChainComplex|AcyclicProj|StdSimplex|CubeBall|LinearAlgebraDual|FreeSubmodule|MembraneIndex|PlaneReduction|CircleWinding|KroneckerRed|Omega5)", AT, ""),
 # --- manifolds and bordism
 (r"PinPlus", MF + "/PinPlusBordism", "PinPlus"), (r"(Ambient|Equatorial|PinEnh|PolarPin|SignCover|Surface|Torus(?!Bundle))", MF + "/SurfacePinLifts", ""),
 (r"(CharSurface|GM|Guillou|Brown(?!Pump)|ArfInv)", MF + "/CharacteristicSurfaces", ""),
 (r"(Rokhlin|AlgebraicRokhlin|SpinRokhlin|SixteenDvd|FaithfulSixteen|CharacteristicSquare)", MF + "/Rokhlin", ""),
 (r"(Smith|SyntheticSmith)", MF + "/Smith", ""),
 (r"(KT|SpinBord|SpinSigma|SpinWu|Tangential|T2|Bordism|Unoriented|NonHausdorff|HandleTrade)", MF + "/Bordism", ""),
 (r"(AbelianSurgery|Surgery|WRT|FigureEight)", MF + "/ThreeManifolds", ""),
 (r"(Collar|Disk|HalfSpace|Manifold|ContMDiff|BdNormal|Bd[A-FH-Z]|Boundary)", MF, ""),
 # --- quadratic forms, number fields
 (r"(E8|EvenLat|EvenUni|EvenShell|Odd|LatticeSig|LatticePrim|LatticeMeta|LatticeTheta|LatticeContent|LatticeCharacter|Hasse|HilbertS|HilbertP|Padic|BlockSig|ThetaDef|ThetaMod|ThetaS|Eichler|Unit[BCV]|Hyperb|SplitHyp|VanDer|QuadraticGauss|MultivarPoi|GeneratorNon|SignatureAdd|CharacterAsym|WeightedContour|PolarContour)", QF, ""),
 (r"(QCyc|QSqrt|PolyQuot|Mertens|QNumber|QLevel)", NF, ""),
 # --- probability, analysis
 (r"LDP\.", PR + "/LargeDeviations", "LDP."), (r"MarkovSemigroups\.", PR + "/MarkovSemigroups", "MarkovSemigroups."),
 (r"Itô\.", PR + "/Ito", "Itô."), (r"(BeliefP)", PR + "/BeliefPropagation", ""), (r"(Bethe|PartitionFromM|LoopExpansion)", PR + "/BeliefPropagation", ""),
 (r"(Autocorr|CorrelatedMean|Verified|ReversibleExit|ReversibleWin|ResponseSeq)", PR, ""),
 (r"(Matrix|CartanFinal|SU2Compact|Pauli|GTCommut|SO4W|Simultaneous)", AN + "/Matrices", ""), (r"MathlibAux\.", AN + "/Matrices", "MathlibAux."),
 (r"(Laplace|Gamma|Hardy|Anisotropic|Riccati|ContinuumCat|PowerLog|InwardFlow|ChordW|SimpleCurve|AperiodicL|SmoothCyl)", AN, ""),
 (r"APSEta\.", AN + "/EtaInvariant", "APSEta."), (r"Resurgence\.", AN + "/Resurgence", "Resurgence."),
 # --- categories and quantum groups
 (r"Uqsl", CT + "/QuantumGroups", ""), (r"(QuantumGroup|RestrictedUq|SmallQ|RepUq|Coideal|Onsager(?!W))", CT + "/QuantumGroups", ""),
 (r"(SU2k|SU3k|KacW|FibonacciMTC|FibonacciBr|IsingBr|IsingHopf|ModularityT|SelfDualM|ModularDataS|FPDim|Frob|Fusion|D2F|TQFT|GappedPhaseC|TorusBundle|ConicalSurf|GappedWalls)", CT + "/ModularData", ""),
 (r"(Center(Eq|Fun|Bip|Half)|Drinfeld|VecG|S3Center|ToricCode|StringNet)", CT + "/DrinfeldCenter", ""),
 (r"(Ribbon|Muger|KLinear|Spherical(Cat)|Temper|Jones|BraidG)", CT, ""),
 (r"Schellekens\.", CT + "/HolomorphicVOA", "Schellekens."),
 (r"SymTFT\.", QFT + "/SymTFT", "SymTFT."),
 # --- gravity first where names collide with other areas
 (r"(FRScreen|GalileanP|DESI|Alcock|Slow|Cosmo|FLRW|DarkE|DarkR|DarkSector|BBN|EW|Electroweak|Sphaler|SFDM|FangGu|VacuumMag|CausalSetDark|EntropicGravityD|JacobsonT|HolographicD|ClassificationTableD|FractonDark|QTheoryNo|GibbsDuhem|CutoffFree)", CO, ""),
 (r"(BHL)", QFT + "/StandardModel", ""),
 (r"(Horizon|BH|DeS|Kerr(?!S)|Kottler|Scramb|Spherical(St)|Stationary|NoHair|Mazur|Area|DrivenKerr|CardyC)", RL + "/Horizons", ""),
 (r"(Penrose|HawkingPen|Raych|Focal|NullG|Optical|CausalStr|Cauchy|WaveC|WaveE|EnergyC)", RL + "/Singularities", ""),
 (r"(Curv|Einstein|ExactS|Lorentz|Levi|Riem|Bundle|ADMF|KerrS|Nonlin|LinearizedEFE|Transverse|Gravitational|Equivalence|RadialShift|FlowMetric|HigherCurv)", RL, ""),
 (r"(Induced|Emergent|CondensationG|MicroscopicC|Supertr|PropagationC|ProperTimeE|Regulat|KineticTetrad|DiracKineticTr|HeatKernel|SphereHeat|Sakharov|ThreeSetting)", RL + "/InducedGravity", ""),
 (r"ADW\.", RL + "/TetradCondensate", "ADW."), (r"(ADW|Tetrad|Vestigial|WetterichN|SU2Pseudo|LatticeWeightS|QuaternionG|FermionBag|GaugeFermionB|HubbardStrat)", RL + "/TetradCondensate", ""),
 # --- condensed matter
 (r"TopologicalBand\.", CM + "/TopologicalBands", "TopologicalBand."), (r"MagnetizedTorus\.", CM + "/MagnetizedTorus", "MagnetizedTorus."),
 (r"GrapheneBand\.", CM + "/Graphene", "GrapheneBand."), (r"(Graphene|DiracFluid|QuasiOneD)", CM + "/Graphene", ""),
 (r"(BdG|NbRe|TRIM|ChernB|BlochB|FermiPoint|SpectralK|SpectralR|ScalarBubble|CondensedMatterA)", CM + "/TopologicalSuperconductors", ""),
 (r"(Phononic|Acoustic(Bl)|BandGap|Layered|PhononW|MaxwellG|Effective|FinitePeriodicC|Cylindrical)", CM + "/Metamaterials", ""),
 (r"(NonHerm|ExceptionalP)", CM + "/NonHermitian", ""),
 (r"(NEGF|Landauer|FiniteLead|Kramers)", CM + "/Transport", ""), (r"Electrothermal\.", CM + "/Electrothermal", "Electrothermal."),
 (r"(Chirality|Golter|GTWeyl|TPF|Villain|Wilson|SMG|SPT|Kitaev|LatticeHam|FKGapped|GappedI|KMatrix|Gauging|OnsagerW|BrownPump|FGDual)", CM + "/ChiralLatticeFermions", ""),
 (r"(KibbleZ)", CM, ""),
 # --- field theory
 (r"LatticeGauge\.", QFT + "/LatticeGauge", "LatticeGauge."), (r"DKMBootstrap\.", QFT + "/Bootstrap", "DKMBootstrap."),
 (r"DoubleCopy\.", QFT + "/DoubleCopy", "DoubleCopy."), (r"SoftTheorems\.", QFT + "/SoftTheorems", "SoftTheorems."), (r"Carrollian\.", QFT + "/Carrollian", "Carrollian."),
 (r"GloriosoLiu\.", QFT + "/SchwingerKeldysh/GloriosoLiu", "GloriosoLiu."), (r"(SKD|SecondO|ThirdO|HigherO|CGL|Kappa)", QFT + "/SchwingerKeldysh", ""),
 (r"(Z16|Sixteen(C|f)|Anomaly|ChargeRes|MixedCh|HiddenS|Virasoro|ModularInv|Generation|Wang|SMF)", QFT + "/Anomalies", ""),
 (r"(Spin10|Spin4|CFL|ChiralSSB|CKM|CPP|LightQ|QuarkR|ScalarR|MajoranaR|Majorana|Lepton|Neutrino|Strong|SubstrateA|SubstrateI|ThetaV|InstantonZ)", QFT + "/StandardModel", ""),
 (r"(Casini|RT|Holographic|EntropicC)", QFT + "/Entanglement", ""),
 (r"(Gauge|CenterS|CenterV|Fracton)", QFT, ""),
 # --- statistical mechanics
 (r"QuantumCrooks\.", SM + "/QuantumFluctuations", "QuantumCrooks."), (r"CrooksAnalogHawking\.", AG + "/Fluctuations", "CrooksAnalogHawking."),
 (r"ETH\.", SM + "/ETH", "ETH."), (r"(Ising|Griff|Simon|ClassicalIsing|Binder)", SM + "/Ising", ""),
 (r"(FiniteGibbs|FiniteKMS|FinitePositive|FiniteGram|FiniteBlock|FiniteDeph|FiniteDiag|FiniteRelax|ContinuousRet|RetainedGibbsM|SpectralReg)", SM + "/GibbsStates", ""),
 (r"(Lindblad|GKSL|Oscillator|PhononBath|DampedTwo|FiniteBand|QuadraticBath|LossyDens)", SM + "/OpenSystems", ""),
 (r"Control\.", SM + "/Control", "Control."),
 # --- quantum mechanics
 (r"(Molec|Coul|Kato|Kinetic|Hydrogen|Hohen|Levy|Electron|External|SymmetryS|FermiH)", QM, ""),
 # --- analogue gravity
 (r"Magnetized", AG + "/MagnetizedFlow", ""), (r"ClassicalFlow", "FluidDynamics", ""),
 (r"(Acoustic|Analog|Hawking|WKB|Stimul|L3|Evap|Condensate|Ratio|Sheared|Polariton)", AG, ""),
]

def place(name):
    for pat, folder, drop in RULES:
        if re.match(pat, name):
            leaf = name[len(drop):] if drop and name.startswith(drop) else name
            if not re.match(r"[A-Z]", leaf): leaf = name.rsplit(".", 1)[-1]
            return folder.replace("/", ".") + "." + leaf
    return None

def main():
    rev = sys.argv[1] if len(sys.argv) > 1 else "origin/main"
    data = subprocess.run(["git", "archive", rev, "lean/" + ROOT_OLD], capture_output=True, check=True).stdout
    rows, missing = [], []
    for m in (t := tarfile.open(fileobj=io.BytesIO(data))):
        if not m.name.endswith(".lean"): continue
        name = m.name[len("lean/" + ROOT_OLD) + 1:-5].replace("/", ".")
        new = place(name)
        if new: rows.append((f"{ROOT_OLD}.{name}", f"{ROOT_NEW}.{new}", t.extractfile(m).read().count(b"\n")))
        else: missing.append(name)
    rows.sort()
    dup = [k for k, n in collections.Counter(r[1].lower() for r in rows).items() if n > 1]
    if len(sys.argv) > 2:
        with open(sys.argv[2], "w") as f:
            f.write("old\tnew\tlines\n" + "".join(f"{a}\t{b}\t{c}\n" for a, b, c in rows))
    size = collections.Counter("/".join(r[1].split(".")[1:-1]) for r in rows)
    for k in sorted(size): print(f"{size[k]:5}  {k}")
    print(len(rows), "placed;", len(missing), "unplaced", missing, "; clashes", dup)
    return bool(missing or dup)

if __name__ == "__main__": sys.exit(main())
