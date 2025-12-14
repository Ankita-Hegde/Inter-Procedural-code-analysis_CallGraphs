package analysis.exercise1;

import analysis.CallGraph;
import analysis.CallGraphAlgorithm;

import java.util.*;
import java.util.stream.Collectors;
import javax.annotation.Nonnull;

import sootup.core.jimple.common.expr.JStaticInvokeExpr;
import sootup.core.jimple.common.stmt.JInvokeStmt;
import sootup.core.jimple.common.stmt.Stmt;
import sootup.core.signatures.MethodSignature;
import sootup.core.typehierarchy.TypeHierarchy;
import sootup.core.types.ClassType;
import sootup.java.core.JavaSootClass;
import sootup.java.core.JavaSootMethod;
import sootup.java.core.views.JavaView;

public class CHAAlgorithm extends CallGraphAlgorithm {

    @Nonnull
    @Override
    protected String getAlgorithm() {
        return "CHA";
    }

    @Override
    protected void populateCallGraph(@Nonnull JavaView view, @Nonnull CallGraph cg) {
        // Your implementation goes here, also feel free to add methods as needed
        // To get your entry points we prepared getEntryPoints(view) in the superclass for you

        Queue<MethodSignature> worklist = new ArrayDeque<>();
        Set<MethodSignature> visited = new HashSet<>();
        TypeHierarchy typeHierarchy = view.getTypeHierarchy();

        getEntryPoints(view).forEach(entryPoint -> {
            worklist.add(entryPoint);
            cg.addNode(entryPoint);
        });

        while (!worklist.isEmpty()) {
            MethodSignature current = worklist.poll();
            if (!visited.add(current)) continue;

            Optional<JavaSootMethod> javaSootMethod = view.getMethod(current);
            if (!javaSootMethod.isPresent()) {
                continue;
            }
            if (!javaSootMethod.get().hasBody()) {
                continue;
            }
            for (final Stmt stmt : javaSootMethod.get().getBody().getStmts()) {
                if (stmt instanceof JInvokeStmt) {
                    MethodSignature invocationMethod = ((JInvokeStmt) stmt).getInvokeExpr().getMethodSignature();
                    Set<Optional<JavaSootMethod>> targets = resolveTargets(stmt, invocationMethod, typeHierarchy, view);
                    buildCallGraph(cg, targets, current, visited, worklist);
                }
            }
        }
    }

    private void buildCallGraph(CallGraph cg, Set<Optional<JavaSootMethod>> targets, MethodSignature current, Set<MethodSignature> visited, Queue<MethodSignature> worklist) {
        for (Optional<JavaSootMethod> target : targets) {
            if (target.isPresent()) {
                MethodSignature targetSig = target.get().getSignature();
                if (!cg.hasNode(targetSig)) {
                    cg.addNode(targetSig);
                }
                if (!cg.hasEdge(current, targetSig)) {
                    cg.addEdge(current, targetSig);
                }
                if (!visited.contains(targetSig)) {
                    worklist.add(targetSig);
                }
            }
        }
    }

    private Set<Optional<JavaSootMethod>> resolveTargets(final Stmt stmt, final MethodSignature invocationMethod, final TypeHierarchy typeHierarchy, final JavaView view) {
        Set<Optional<JavaSootMethod>> targets = new HashSet<>();

        if (!view.getClass(invocationMethod.getDeclClassType()).isPresent()) {
            return Collections.emptySet();
        }

        if (invocationMethod.getName().equals("<init>")) {
            Optional<JavaSootClass> sootClass = view.getClass(invocationMethod.getDeclClassType());
            if (sootClass.isPresent()) {
                Optional<JavaSootMethod> method = sootClass.get().getMethod(invocationMethod.getSubSignature());
                targets.add(method);
            }
            return targets;
        }

        if (stmt.getInvokeExpr() instanceof JStaticInvokeExpr) {
            targets.add(view.getMethod(invocationMethod));
            return targets;
        }

        Set<ClassType> toProcess = new HashSet<>();

        if (typeHierarchy.isInterface(invocationMethod.getDeclClassType())) {
            targets.add(view.getMethod(invocationMethod));
            toProcess.addAll(typeHierarchy.implementersOf(invocationMethod.getDeclClassType()).collect(Collectors.toSet()));
        } else {
            toProcess.addAll(typeHierarchy.subtypesOf(invocationMethod.getDeclClassType()).collect(Collectors.toSet()));
        }

        toProcess.add(invocationMethod.getDeclClassType());

        for (ClassType ct : toProcess) {
            Optional<JavaSootClass> cls = view.getClass(ct);
            if (!cls.isPresent() || cls.get().isAbstract()) continue;

            resolveMethodInClass(ct, invocationMethod, typeHierarchy, view)
                    .ifPresent(m -> targets.add(Optional.of(m)));
        }
        return targets;
    }

    private Optional<JavaSootMethod> resolveMethodInClass(ClassType declClassType, MethodSignature invocationMethod, TypeHierarchy hierarchy, JavaView view) {
        ClassType current = declClassType;
        while (true) {
            Optional<JavaSootClass> klass = view.getClass(current);
            if (klass.isPresent()) {
                Optional<JavaSootMethod> m =
                        klass.get().getMethod(invocationMethod.getSubSignature());
                if (m.isPresent()) {
                    return m;
                }
            }

            Optional<ClassType> superClass = hierarchy.superClassOf(current);
            if (!superClass.isPresent() ||
                    superClass.get().getClassName().equals("Object")) {
                return Optional.empty();
            }

            current = superClass.get();
        }
    }
}
